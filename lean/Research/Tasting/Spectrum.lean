import Research.Tasting.Matrix
import Research.Tasting.Parameters
import Research.Tasting.Glue

namespace Tasting

/-- One fixed countable class attains the prescribed rate for every large horizon. -/
theorem spectrum : Spectrum :=
  of_blocks (params finiteBlocks)

end Tasting

#print axioms Tasting.spectrum
