module

public import MarketFirstBridge.UniformGeometry

@[expose] public section

namespace UniformGeometryRegistry

open MarketFirstBridge.UniformGeometry

/-- Uniform rank-product law for ordinary exponential markets with sublinear worker surplus. -/
theorem uniformRankProduct : UniformRankProductLaw :=
  MarketFirstBridge.UniformGeometry.uniformRankProduct

/-- Uniform utility calibration for both sides, averaging over matched workers on the worker side. -/
theorem uniformUtilityCalibration : UniformUtilityCalibrationLaw :=
  MarketFirstBridge.UniformGeometry.uniformUtilityCalibration

end UniformGeometryRegistry
