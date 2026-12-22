# Marron-Wand (1992), Table 1, printed p.720, first ten mixtures.
# Read from the scanned primary PDF; every sd below is a STANDARD DEVIATION.
mw_densities <- list(
  gaussian = list(label = "Gaussian", w = 1, mu = 0, sd = 1),
  skewed = list(label = "Skewed unimodal", w = c(1/5, 1/5, 3/5), mu = c(0, 1/2, 13/12), sd = c(1, 2/3, 5/9)),
  strongly_skewed = list(label = "Strongly skewed", w = rep(1/8, 8), mu = 3 * ((2/3)^(0:7) - 1), sd = (2/3)^(0:7)),
  kurtotic = list(label = "Kurtotic unimodal", w = c(2/3, 1/3), mu = c(0, 0), sd = c(1, 1/10)),
  outlier = list(label = "Outlier", w = c(1/10, 9/10), mu = c(0, 0), sd = c(1, 1/10)),
  bimodal = list(label = "Bimodal", w = c(1/2, 1/2), mu = c(-1, 1), sd = c(2/3, 2/3)),
  separated = list(label = "Separated bimodal", w = c(1/2, 1/2), mu = c(-3/2, 3/2), sd = c(1/2, 1/2)),
  skewed_bimodal = list(label = "Skewed bimodal", w = c(3/4, 1/4), mu = c(0, 3/2), sd = c(1, 1/3)),
  trimodal = list(label = "Trimodal", w = c(9/20, 9/20, 1/10), mu = c(-6/5, 6/5, 0), sd = c(3/5, 3/5, 1/4)),
  claw = list(label = "Claw", w = c(1/2, rep(1/10, 5)), mu = c(0, (0:4)/2 - 1), sd = c(1, rep(1/10, 5)))
)
