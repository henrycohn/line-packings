module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27928Box14.Bounds

/-! # Gram checks for row 27928 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27928_14_gram51_run : box27928_14_gram1_right.bind (run row27928Orientation.signs 0 0x0) = box27928_14_gram1_right :=
  run_from_zero row27928Orientation.signs 0 box27928_14_gram1_right

private def box27928_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_right 0 0 1 9 (66967356272921) false).map Grid.toRows)
private def box27928_14_gram51_left : Option (Grid 12) := box27928_14_gram51_leftRows.map Grid.ofRows
private theorem box27928_14_gram51_left_eq : splitChild? row27928Orientation.signs box27928_14_gram1_right 0 0 1 9 (66967356272921) false = box27928_14_gram51_left := by decide +kernel

private def box27928_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram1_right 0 0 1 9 (66967356272921) true).map Grid.toRows)
private def box27928_14_gram51_right : Option (Grid 12) := box27928_14_gram51_rightRows.map Grid.ofRows
private theorem box27928_14_gram51_right_eq : splitChild? row27928Orientation.signs box27928_14_gram1_right 0 0 1 9 (66967356272921) true = box27928_14_gram51_right := by decide +kernel

private def box27928_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram51_left.bind (run row27928Orientation.signs 2 0x82912190))).map Grid.toRows)
private def box27928_14_gram52_run0 : Option (Grid 12) := box27928_14_gram52_run0Rows.map Grid.ofRows
private theorem box27928_14_gram52_run0_eq : (box27928_14_gram51_left.bind (run row27928Orientation.signs 2 0x82912190)) = box27928_14_gram52_run0 := by decide +kernel

private theorem box27928_14_gram52_run : box27928_14_gram51_left.bind (run row27928Orientation.signs 2 0x82912190) = box27928_14_gram52_run0 :=
  box27928_14_gram52_run0_eq

private def box27928_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram52_run0 0 0 1 6 (126651023567339) false).map Grid.toRows)
private def box27928_14_gram52_left : Option (Grid 12) := box27928_14_gram52_leftRows.map Grid.ofRows
private theorem box27928_14_gram52_left_eq : splitChild? row27928Orientation.signs box27928_14_gram52_run0 0 0 1 6 (126651023567339) false = box27928_14_gram52_left := by decide +kernel

private def box27928_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram52_run0 0 0 1 6 (126651023567339) true).map Grid.toRows)
private def box27928_14_gram52_right : Option (Grid 12) := box27928_14_gram52_rightRows.map Grid.ofRows
private theorem box27928_14_gram52_right_eq : splitChild? row27928Orientation.signs box27928_14_gram52_run0 0 0 1 6 (126651023567339) true = box27928_14_gram52_right := by decide +kernel

private def box27928_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram52_left.bind (run row27928Orientation.signs 1 0x5261))).map Grid.toRows)
private def box27928_14_gram53_run0 : Option (Grid 12) := box27928_14_gram53_run0Rows.map Grid.ofRows
private theorem box27928_14_gram53_run0_eq : (box27928_14_gram52_left.bind (run row27928Orientation.signs 1 0x5261)) = box27928_14_gram53_run0 := by decide +kernel

private theorem box27928_14_gram53_run : box27928_14_gram52_left.bind (run row27928Orientation.signs 1 0x5261) = box27928_14_gram53_run0 :=
  box27928_14_gram53_run0_eq

private def box27928_14_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram53_run0 0 0 1 9 (49842437551797) false).map Grid.toRows)
private def box27928_14_gram53_left : Option (Grid 12) := box27928_14_gram53_leftRows.map Grid.ofRows
private theorem box27928_14_gram53_left_eq : splitChild? row27928Orientation.signs box27928_14_gram53_run0 0 0 1 9 (49842437551797) false = box27928_14_gram53_left := by decide +kernel

private def box27928_14_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram53_run0 0 0 1 9 (49842437551797) true).map Grid.toRows)
private def box27928_14_gram53_right : Option (Grid 12) := box27928_14_gram53_rightRows.map Grid.ofRows
private theorem box27928_14_gram53_right_eq : splitChild? row27928Orientation.signs box27928_14_gram53_run0 0 0 1 9 (49842437551797) true = box27928_14_gram53_right := by decide +kernel

private def box27928_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram53_left.bind (run row27928Orientation.signs 7 0x21908410a1968091903186219521))).map Grid.toRows)
private def box27928_14_gram54_run0 : Option (Grid 12) := box27928_14_gram54_run0Rows.map Grid.ofRows
private theorem box27928_14_gram54_run0_eq : (box27928_14_gram53_left.bind (run row27928Orientation.signs 7 0x21908410a1968091903186219521)) = box27928_14_gram54_run0 := by decide +kernel

private theorem box27928_14_gram54_run : box27928_14_gram53_left.bind (run row27928Orientation.signs 7 0x21908410a1968091903186219521) = box27928_14_gram54_run0 :=
  box27928_14_gram54_run0_eq

private def box27928_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram54_run0 0 0 1 6 (112303716014353) false).map Grid.toRows)
private def box27928_14_gram54_left : Option (Grid 12) := box27928_14_gram54_leftRows.map Grid.ofRows
private theorem box27928_14_gram54_left_eq : splitChild? row27928Orientation.signs box27928_14_gram54_run0 0 0 1 6 (112303716014353) false = box27928_14_gram54_left := by decide +kernel

private def box27928_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram54_run0 0 0 1 6 (112303716014353) true).map Grid.toRows)
private def box27928_14_gram54_right : Option (Grid 12) := box27928_14_gram54_rightRows.map Grid.ofRows
private theorem box27928_14_gram54_right_eq : splitChild? row27928Orientation.signs box27928_14_gram54_run0 0 0 1 6 (112303716014353) true = box27928_14_gram54_right := by decide +kernel

private def box27928_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram54_left.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398a196b95395616031))).map Grid.toRows)
private def box27928_14_gram55_run0 : Option (Grid 12) := box27928_14_gram55_run0Rows.map Grid.ofRows
private theorem box27928_14_gram55_run0_eq : (box27928_14_gram54_left.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398a196b95395616031)) = box27928_14_gram55_run0 := by decide +kernel

private theorem box27928_14_gram55_run : box27928_14_gram54_left.bind (run row27928Orientation.signs 11 0xb398b983b398b983b398b983b398a196b95395616031) = box27928_14_gram55_run0 :=
  box27928_14_gram55_run0_eq

private def box27928_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram55_run0 0 0 1 9 (41279978191235) false).map Grid.toRows)
private def box27928_14_gram55_left : Option (Grid 12) := box27928_14_gram55_leftRows.map Grid.ofRows
private theorem box27928_14_gram55_left_eq : splitChild? row27928Orientation.signs box27928_14_gram55_run0 0 0 1 9 (41279978191235) false = box27928_14_gram55_left := by decide +kernel

private def box27928_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram55_run0 0 0 1 9 (41279978191235) true).map Grid.toRows)
private def box27928_14_gram55_right : Option (Grid 12) := box27928_14_gram55_rightRows.map Grid.ofRows
private theorem box27928_14_gram55_right_eq : splitChild? row27928Orientation.signs box27928_14_gram55_run0 0 0 1 9 (41279978191235) true = box27928_14_gram55_right := by decide +kernel

private def box27928_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram55_left.bind (run row27928Orientation.signs 32 0x642042b7b4724062b491b29140919420b19842b7b186b983b691b4916491b29142914091b398b198b186b695b98394a186912190b398a1968193b983b953609195619031))).map Grid.toRows)
private def box27928_14_gram56_run0 : Option (Grid 12) := box27928_14_gram56_run0Rows.map Grid.ofRows
private theorem box27928_14_gram56_run0_eq : (box27928_14_gram55_left.bind (run row27928Orientation.signs 32 0x642042b7b4724062b491b29140919420b19842b7b186b983b691b4916491b29142914091b398b198b186b695b98394a186912190b398a1968193b983b953609195619031)) = box27928_14_gram56_run0 := by decide +kernel

private def box27928_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram56_run0.bind (run row27928Orientation.signs 2 0x642042b7))).map Grid.toRows)
private def box27928_14_gram56_run32 : Option (Grid 12) := box27928_14_gram56_run32Rows.map Grid.ofRows
private theorem box27928_14_gram56_run32_eq : (box27928_14_gram56_run0.bind (run row27928Orientation.signs 2 0x642042b7)) = box27928_14_gram56_run32 := by decide +kernel

private theorem box27928_14_gram56_run : box27928_14_gram55_left.bind (run row27928Orientation.signs 34 0x642042b7b4724062b491b29140919420b19842b7b186b983b691b4916491b29142914091b398b198b186b695b98394a186912190b398a1968193b983b953609195619031) = box27928_14_gram56_run32 :=
  run_from_eq row27928Orientation.signs 32 2 0x642042b7b4724062b491b29140919420b19842b7b186b983b691b4916491b29142914091b398b198b186b695b98394a186912190b398a1968193b983b953609195619031 box27928_14_gram56_run0_eq (box27928_14_gram56_run32_eq)

def box27928_14_gram56 : Tree 12 := .close 34 0x642042b7b4724062b491b29140919420b19842b7b186b983b691b4916491b29142914091b398b198b186b695b98394a186912190b398a1968193b983b953609195619031
private theorem box27928_14_gram56_checked : box27928_14_gram56.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram56_run (by decide +kernel)

private def box27928_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram55_right.bind (run row27928Orientation.signs 32 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983b0836083a062a89186916391a2918291a091809140919261526194a0219063a9b398a1962196b16581938093b983b953a062a391a29160919561926190312190))).map Grid.toRows)
private def box27928_14_gram57_run0 : Option (Grid 12) := box27928_14_gram57_run0Rows.map Grid.ofRows
private theorem box27928_14_gram57_run0_eq : (box27928_14_gram55_right.bind (run row27928Orientation.signs 32 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983b0836083a062a89186916391a2918291a091809140919261526194a0219063a9b398a1962196b16581938093b983b953a062a391a29160919561926190312190)) = box27928_14_gram57_run0 := by decide +kernel

private def box27928_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram57_run0.bind (run row27928Orientation.signs 32 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983))).map Grid.toRows)
private def box27928_14_gram57_run32 : Option (Grid 12) := box27928_14_gram57_run32Rows.map Grid.ofRows
private theorem box27928_14_gram57_run32_eq : (box27928_14_gram57_run0.bind (run row27928Orientation.signs 32 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983)) = box27928_14_gram57_run32 := by decide +kernel

private def box27928_14_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram57_run32.bind (run row27928Orientation.signs 15 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b4916491))).map Grid.toRows)
private def box27928_14_gram57_run64 : Option (Grid 12) := box27928_14_gram57_run64Rows.map Grid.ofRows
private theorem box27928_14_gram57_run64_eq : (box27928_14_gram57_run32.bind (run row27928Orientation.signs 15 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b4916491)) = box27928_14_gram57_run64 := by decide +kernel

private theorem box27928_14_gram57_run : box27928_14_gram55_right.bind (run row27928Orientation.signs 79 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983b0836083a062a89186916391a2918291a091809140919261526194a0219063a9b398a1962196b16581938093b983b953a062a391a29160919561926190312190) = box27928_14_gram57_run64 :=
  run_from_eq row27928Orientation.signs 32 47 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983b0836083a062a89186916391a2918291a091809140919261526194a0219063a9b398a1962196b16581938093b983b953a062a391a29160919561926190312190 box27928_14_gram57_run0_eq (run_from_eq row27928Orientation.signs 32 15 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983 box27928_14_gram57_run32_eq (box27928_14_gram57_run64_eq))

def box27928_14_gram57 : Tree 12 := .close 79 0x942194b02130942032b8b0a842b7ba74b274b472a062a7426042b49164914291942042b7b186b274b983b283b653b472b49142914091b06194a042b7b386b186b983b283b653b253a062b4914091532194a03210b398a296b186b695b983b0836083a062a89186916391a2918291a091809140919261526194a0219063a9b398a1962196b16581938093b983b953a062a391a29160919561926190312190
private theorem box27928_14_gram57_checked : box27928_14_gram57.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram57_run (by decide +kernel)

def box27928_14_gram55 : Tree 12 := .split 11 0xb398b983b398b983b398b983b398a196b95395616031 1 9 (41279978191235) box27928_14_gram56 box27928_14_gram57
private theorem box27928_14_gram55_checked : box27928_14_gram55.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram55_run box27928_14_gram55_left_eq box27928_14_gram55_right_eq box27928_14_gram56_checked box27928_14_gram57_checked

private def box27928_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram54_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b983b95395215321b398b983846352613210b398a296a1962196b9538691a291829195619461436192616431))).map Grid.toRows)
private def box27928_14_gram58_run0 : Option (Grid 12) := box27928_14_gram58_run0Rows.map Grid.ofRows
private theorem box27928_14_gram58_run0_eq : (box27928_14_gram54_right.bind (run row27928Orientation.signs 32 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b983b95395215321b398b983846352613210b398a296a1962196b9538691a291829195619461436192616431)) = box27928_14_gram58_run0 := by decide +kernel

private def box27928_14_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram58_run0.bind (run row27928Orientation.signs 20 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398))).map Grid.toRows)
private def box27928_14_gram58_run32 : Option (Grid 12) := box27928_14_gram58_run32Rows.map Grid.ofRows
private theorem box27928_14_gram58_run32_eq : (box27928_14_gram58_run0.bind (run row27928Orientation.signs 20 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398)) = box27928_14_gram58_run32 := by decide +kernel

private theorem box27928_14_gram58_run : box27928_14_gram54_right.bind (run row27928Orientation.signs 52 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b983b95395215321b398b983846352613210b398a296a1962196b9538691a291829195619461436192616431) = box27928_14_gram58_run32 :=
  run_from_eq row27928Orientation.signs 32 20 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b983b95395215321b398b983846352613210b398a296a1962196b9538691a291829195619461436192616431 box27928_14_gram58_run0_eq (box27928_14_gram58_run32_eq)

private def box27928_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram58_run32 0 0 1 9 (41279978191235) false).map Grid.toRows)
private def box27928_14_gram58_left : Option (Grid 12) := box27928_14_gram58_leftRows.map Grid.ofRows
private theorem box27928_14_gram58_left_eq : splitChild? row27928Orientation.signs box27928_14_gram58_run32 0 0 1 9 (41279978191235) false = box27928_14_gram58_left := by decide +kernel

private def box27928_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27928Orientation.signs box27928_14_gram58_run32 0 0 1 9 (41279978191235) true).map Grid.toRows)
private def box27928_14_gram58_right : Option (Grid 12) := box27928_14_gram58_rightRows.map Grid.ofRows
private theorem box27928_14_gram58_right_eq : splitChild? row27928Orientation.signs box27928_14_gram58_run32 0 0 1 9 (41279978191235) true = box27928_14_gram58_right := by decide +kernel

private def box27928_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram58_left.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283b953b65373627642a891869184916491a3918291926152614231952194a0219063a9b398a196b1658193b983b953a062a352a391609195615261903195212190))).map Grid.toRows)
private def box27928_14_gram59_run0 : Option (Grid 12) := box27928_14_gram59_run0Rows.map Grid.ofRows
private theorem box27928_14_gram59_run0_eq : (box27928_14_gram58_left.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283b953b65373627642a891869184916491a3918291926152614231952194a0219063a9b398a196b1658193b983b953a062a352a391609195615261903195212190)) = box27928_14_gram59_run0 := by decide +kernel

private def box27928_14_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram59_run0.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283))).map Grid.toRows)
private def box27928_14_gram59_run32 : Option (Grid 12) := box27928_14_gram59_run32Rows.map Grid.ofRows
private theorem box27928_14_gram59_run32_eq : (box27928_14_gram59_run0.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283)) = box27928_14_gram59_run32 := by decide +kernel

private def box27928_14_gram59_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram59_run32.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a8))).map Grid.toRows)
private def box27928_14_gram59_run64 : Option (Grid 12) := box27928_14_gram59_run64Rows.map Grid.ofRows
private theorem box27928_14_gram59_run64_eq : (box27928_14_gram59_run32.bind (run row27928Orientation.signs 32 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a8)) = box27928_14_gram59_run64 := by decide +kernel

private def box27928_14_gram59_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram59_run64.bind (run row27928Orientation.signs 12 0x42b7b497b486b983b653b9729472974297b164a8b398b198))).map Grid.toRows)
private def box27928_14_gram59_run96 : Option (Grid 12) := box27928_14_gram59_run96Rows.map Grid.ofRows
private theorem box27928_14_gram59_run96_eq : (box27928_14_gram59_run64.bind (run row27928Orientation.signs 12 0x42b7b497b486b983b653b9729472974297b164a8b398b198)) = box27928_14_gram59_run96 := by decide +kernel

private theorem box27928_14_gram59_run : box27928_14_gram58_left.bind (run row27928Orientation.signs 108 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283b953b65373627642a891869184916491a3918291926152614231952194a0219063a9b398a196b1658193b983b953a062a352a391609195615261903195212190) = box27928_14_gram59_run96 :=
  run_from_eq row27928Orientation.signs 32 76 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283b953b65373627642a891869184916491a3918291926152614231952194a0219063a9b398a196b1658193b983b953a062a352a391609195615261903195212190 box27928_14_gram59_run0_eq (run_from_eq row27928Orientation.signs 32 44 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283 box27928_14_gram59_run32_eq (run_from_eq row27928Orientation.signs 32 12 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a8 box27928_14_gram59_run64_eq (box27928_14_gram59_run96_eq)))

def box27928_14_gram59 : Tree 12 := .close 108 0x42b7b497b486b983b653b9729472974297b164a8b398b19842b784b6b4867194b274b983b283b6537192b972b472974297b1b49164a842b784b6b386b18697b5b27475b3b983b283b6537192b4729742b9327532b49164a842b7b386b1867364b983b283b653b2537642b491849194a064a842b7b386b18697a4b983b283b653a062a74242315321321063a9b39842b7a296b486b983b283b953b65373627642a891869184916491a3918291926152614231952194a0219063a9b398a196b1658193b983b953a062a352a391609195615261903195212190
private theorem box27928_14_gram59_checked : box27928_14_gram59.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box27928_14_gram59_run (by decide +kernel)

private def box27928_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram58_right.bind (run row27928Orientation.signs 3 0x912021969031))).map Grid.toRows)
private def box27928_14_gram60_run0 : Option (Grid 12) := box27928_14_gram60_run0Rows.map Grid.ofRows
private theorem box27928_14_gram60_run0_eq : (box27928_14_gram58_right.bind (run row27928Orientation.signs 3 0x912021969031)) = box27928_14_gram60_run0 := by decide +kernel

private theorem box27928_14_gram60_run : box27928_14_gram58_right.bind (run row27928Orientation.signs 3 0x912021969031) = box27928_14_gram60_run0 :=
  box27928_14_gram60_run0_eq

def box27928_14_gram60 : Tree 12 := .close 3 0x912021969031
private theorem box27928_14_gram60_checked : box27928_14_gram60.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram60_run (by decide +kernel)

def box27928_14_gram58 : Tree 12 := .split 52 0xb398b983b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b253b932b398b983b283b253b398b983b398b983b95395215321b398b983846352613210b398a296a1962196b9538691a291829195619461436192616431 1 9 (41279978191235) box27928_14_gram59 box27928_14_gram60
private theorem box27928_14_gram58_checked : box27928_14_gram58.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram58_run box27928_14_gram58_left_eq box27928_14_gram58_right_eq box27928_14_gram59_checked box27928_14_gram60_checked

def box27928_14_gram54 : Tree 12 := .split 7 0x21908410a1968091903186219521 1 6 (112303716014353) box27928_14_gram55 box27928_14_gram58
private theorem box27928_14_gram54_checked : box27928_14_gram54.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram53_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram54_run box27928_14_gram54_left_eq box27928_14_gram54_right_eq box27928_14_gram55_checked box27928_14_gram58_checked

private def box27928_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram53_right.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a021908410321063a9a296a1968093b2835263a392a1926192b382a062a352a391a29182913291809192615261b251532190216021219092103210a196219681939031))).map Grid.toRows)
private def box27928_14_gram61_run0 : Option (Grid 12) := box27928_14_gram61_run0Rows.map Grid.ofRows
private theorem box27928_14_gram61_run0_eq : (box27928_14_gram53_right.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a021908410321063a9a296a1968093b2835263a392a1926192b382a062a352a391a29182913291809192615261b251532190216021219092103210a196219681939031)) = box27928_14_gram61_run0 := by decide +kernel

private def box27928_14_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram61_run0.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a02190))).map Grid.toRows)
private def box27928_14_gram61_run32 : Option (Grid 12) := box27928_14_gram61_run32Rows.map Grid.ofRows
private theorem box27928_14_gram61_run32_eq : (box27928_14_gram61_run0.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a02190)) = box27928_14_gram61_run32 := by decide +kernel

private def box27928_14_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram61_run32.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a3914391829132914091436192615261))).map Grid.toRows)
private def box27928_14_gram61_run64 : Option (Grid 12) := box27928_14_gram61_run64Rows.map Grid.ofRows
private theorem box27928_14_gram61_run64_eq : (box27928_14_gram61_run32.bind (run row27928Orientation.signs 32 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a3914391829132914091436192615261)) = box27928_14_gram61_run64 := by decide +kernel

private def box27928_14_gram61_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram61_run64.bind (run row27928Orientation.signs 9 0xb863b653b372734286914391329142318621))).map Grid.toRows)
private def box27928_14_gram61_run96 : Option (Grid 12) := box27928_14_gram61_run96Rows.map Grid.ofRows
private theorem box27928_14_gram61_run96_eq : (box27928_14_gram61_run64.bind (run row27928Orientation.signs 9 0xb863b653b372734286914391329142318621)) = box27928_14_gram61_run96 := by decide +kernel

private theorem box27928_14_gram61_run : box27928_14_gram53_right.bind (run row27928Orientation.signs 105 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a021908410321063a9a296a1968093b2835263a392a1926192b382a062a352a391a29182913291809192615261b251532190216021219092103210a196219681939031) = box27928_14_gram61_run96 :=
  run_from_eq row27928Orientation.signs 32 73 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a021908410321063a9a296a1968093b2835263a392a1926192b382a062a352a391a29182913291809192615261b251532190216021219092103210a196219681939031 box27928_14_gram61_run0_eq (run_from_eq row27928Orientation.signs 32 41 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a02190 box27928_14_gram61_run32_eq (run_from_eq row27928Orientation.signs 32 9 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a3914391829132914091436192615261 box27928_14_gram61_run64_eq (box27928_14_gram61_run96_eq)))

def box27928_14_gram61 : Tree 12 := .close 105 0xb863b653b372734286914391329142318621532194a0321063a942b7b486b3867364829381932193b2838463b6536192b3827382a362a06276429132869184916491a39143918291329140914361926152614231903186215321602194a0a190321063a9a296829381932193b283b2536192b382a362a0629132a391829132914091436192615261b2515321602194a021908410321063a9a296a1968093b2835263a392a1926192b382a062a352a391a29182913291809192615261b251532190216021219092103210a196219681939031
private theorem box27928_14_gram61_checked : box27928_14_gram61.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram53_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram61_run (by decide +kernel)

def box27928_14_gram53 : Tree 12 := .split 1 0x5261 1 9 (49842437551797) box27928_14_gram54 box27928_14_gram61
private theorem box27928_14_gram53_checked : box27928_14_gram53.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram52_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram53_run box27928_14_gram53_left_eq box27928_14_gram53_right_eq box27928_14_gram54_checked box27928_14_gram61_checked

private def box27928_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram52_right.bind (run row27928Orientation.signs 2 0x92102196))).map Grid.toRows)
private def box27928_14_gram62_run0 : Option (Grid 12) := box27928_14_gram62_run0Rows.map Grid.ofRows
private theorem box27928_14_gram62_run0_eq : (box27928_14_gram52_right.bind (run row27928Orientation.signs 2 0x92102196)) = box27928_14_gram62_run0 := by decide +kernel

private theorem box27928_14_gram62_run : box27928_14_gram52_right.bind (run row27928Orientation.signs 2 0x92102196) = box27928_14_gram62_run0 :=
  box27928_14_gram62_run0_eq

def box27928_14_gram62 : Tree 12 := .close 2 0x92102196
private theorem box27928_14_gram62_checked : box27928_14_gram62.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram62_run (by decide +kernel)

def box27928_14_gram52 : Tree 12 := .split 2 0x82912190 1 6 (126651023567339) box27928_14_gram53 box27928_14_gram62
private theorem box27928_14_gram52_checked : box27928_14_gram52.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box27928_14_gram52_run box27928_14_gram52_left_eq box27928_14_gram52_right_eq box27928_14_gram53_checked box27928_14_gram62_checked

private def box27928_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27928_14_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190))).map Grid.toRows)
private def box27928_14_gram63_run0 : Option (Grid 12) := box27928_14_gram63_run0Rows.map Grid.ofRows
private theorem box27928_14_gram63_run0_eq : (box27928_14_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190)) = box27928_14_gram63_run0 := by decide +kernel

private theorem box27928_14_gram63_run : box27928_14_gram51_right.bind (run row27928Orientation.signs 4 0x9210219691622190) = box27928_14_gram63_run0 :=
  box27928_14_gram63_run0_eq

def box27928_14_gram63 : Tree 12 := .close 4 0x9210219691622190
private theorem box27928_14_gram63_checked : box27928_14_gram63.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box27928_14_gram63_run (by decide +kernel)

def box27928_14_gram51 : Tree 12 := .split 0 0x0 1 9 (66967356272921) box27928_14_gram52 box27928_14_gram63
theorem box27928_14_gram51_checked : box27928_14_gram51.checkToFrom row27928Orientation.signs (fun _ => false) box27928_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box27928_14_gram51_run box27928_14_gram51_left_eq box27928_14_gram51_right_eq box27928_14_gram52_checked box27928_14_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
