/* A model call must keep the standard library's checked implementation,
   its helper functions and its return enum. */
$include <float/classify.sail>

function ClassifyBinary16(x : bits(16)) -> float_class = float_classify(x)
