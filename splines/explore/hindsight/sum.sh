#!/bin/bash
# summary of disc output: s r price: cells per unit, loss, standard error, longest cell / H
cat "$@" | awk '{k=$1" "$2" "$5;n[k]++;c[k]+=$6;cc[k]+=$6^2;l[k]+=$7;q[k]+=$7^2;h[k]+=$9*$6;h2[k]+=$12*$6;if($8>m[k])m[k]=$8}END{for(k in n){N=n[k];printf "%s n %d cells %.4f se %.4f loss %.5f se %.5f maxL/H %.2f  cells<.05 %.4f <.5 %.4f per unit\n",k,N,c[k]/N,sqrt((cc[k]/N-(c[k]/N)^2)/(N-1+1e-9)),l[k]/N,sqrt((q[k]/N-(l[k]/N)^2)/(N-1+1e-9)),m[k],h[k]/N,h2[k]/N}}' | sort -k1,1n -k2,2g -k3,3g
