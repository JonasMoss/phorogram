# From repository root with Rtools45. Original run uses the same RNG streams.
$env:Path="C:/rtools45/x86_64-w64-mingw32.static.posix/bin;C:/rtools45/usr/bin;"+$env:Path
$source = Get-Content sim/honest_oracle.cpp -Raw
$source.Replace('rep<=120','rep<=48').Replace('n<=4096','n<=32768').Replace('for(int g:{n/2,n,2*n})','if(n<2048) continue; for(int g: (n<=4096 ? vector<int>{2*n,4*n,8*n} : vector<int>{n/4,n/2}))').Replace('%.1f','%.2f') | g++ -x c++ - -O3 -fopenmp -static -o "$env:TEMP/oracle_fine.exe"
if ($LASTEXITCODE) {throw 'Compilation failed'}
& "$env:TEMP/oracle_fine.exe" | Set-Content sim/oracle_fine.csv
if ($LASTEXITCODE) {throw 'Simulation failed'}
& 'C:/Program Files/R/R-4.5.2/bin/Rscript.exe' sim/oracle_constants.R
