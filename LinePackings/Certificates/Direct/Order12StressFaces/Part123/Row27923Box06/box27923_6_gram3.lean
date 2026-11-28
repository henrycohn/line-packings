module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box06.Bounds

/-! # Gram checks for row 27923 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27923_6_gram3_run : box27923_6_gram2_left.bind (run row27923Orientation.signs 0 0x0) = box27923_6_gram2_left :=
  run_from_zero row27923Orientation.signs 0 box27923_6_gram2_left

private def box27923_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram2_left 0 0 1 7 (-66641564686245) false).map Grid.toRows)
private def box27923_6_gram3_left : Option (Grid 12) := box27923_6_gram3_leftRows.map Grid.ofRows
private theorem box27923_6_gram3_left_eq : splitChild? row27923Orientation.signs box27923_6_gram2_left 0 0 1 7 (-66641564686245) false = box27923_6_gram3_left := by decide +kernel

private def box27923_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram2_left 0 0 1 7 (-66641564686245) true).map Grid.toRows)
private def box27923_6_gram3_right : Option (Grid 12) := box27923_6_gram3_rightRows.map Grid.ofRows
private theorem box27923_6_gram3_right_eq : splitChild? row27923Orientation.signs box27923_6_gram2_left 0 0 1 7 (-66641564686245) true = box27923_6_gram3_right := by decide +kernel

private def box27923_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram3_left.bind (run row27923Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27923_6_gram4_run0 : Option (Grid 12) := box27923_6_gram4_run0Rows.map Grid.ofRows
private theorem box27923_6_gram4_run0_eq : (box27923_6_gram3_left.bind (run row27923Orientation.signs 1 0x8271)) = box27923_6_gram4_run0 := by decide +kernel

private theorem box27923_6_gram4_run : box27923_6_gram3_left.bind (run row27923Orientation.signs 1 0x8271) = box27923_6_gram4_run0 :=
  box27923_6_gram4_run0_eq

private def box27923_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram4_run0 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27923_6_gram4_left : Option (Grid 12) := box27923_6_gram4_leftRows.map Grid.ofRows
private theorem box27923_6_gram4_left_eq : splitChild? row27923Orientation.signs box27923_6_gram4_run0 0 0 3 7 (69984104083915) false = box27923_6_gram4_left := by decide +kernel

private def box27923_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram4_run0 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27923_6_gram4_right : Option (Grid 12) := box27923_6_gram4_rightRows.map Grid.ofRows
private theorem box27923_6_gram4_right_eq : splitChild? row27923Orientation.signs box27923_6_gram4_run0 0 0 3 7 (69984104083915) true = box27923_6_gram4_right := by decide +kernel

private def box27923_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753))).map Grid.toRows)
private def box27923_6_gram5_run0 : Option (Grid 12) := box27923_6_gram5_run0Rows.map Grid.ofRows
private theorem box27923_6_gram5_run0_eq : (box27923_6_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753)) = box27923_6_gram5_run0 := by decide +kernel

private theorem box27923_6_gram5_run : box27923_6_gram4_left.bind (run row27923Orientation.signs 5 0xb73173b8b175b783b753) = box27923_6_gram5_run0 :=
  box27923_6_gram5_run0_eq

def box27923_6_gram5 : Tree 12 := .close 5 0xb73173b8b175b783b753
private theorem box27923_6_gram5_checked : box27923_6_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram5_run (by decide +kernel)

private theorem box27923_6_gram6_run : box27923_6_gram4_right.bind (run row27923Orientation.signs 0 0x0) = box27923_6_gram4_right :=
  run_from_zero row27923Orientation.signs 0 box27923_6_gram4_right

private def box27923_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram4_right 0 0 1 7 (-89930292986378) false).map Grid.toRows)
private def box27923_6_gram6_left : Option (Grid 12) := box27923_6_gram6_leftRows.map Grid.ofRows
private theorem box27923_6_gram6_left_eq : splitChild? row27923Orientation.signs box27923_6_gram4_right 0 0 1 7 (-89930292986378) false = box27923_6_gram6_left := by decide +kernel

private def box27923_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram4_right 0 0 1 7 (-89930292986378) true).map Grid.toRows)
private def box27923_6_gram6_right : Option (Grid 12) := box27923_6_gram6_rightRows.map Grid.ofRows
private theorem box27923_6_gram6_right_eq : splitChild? row27923Orientation.signs box27923_6_gram4_right 0 0 1 7 (-89930292986378) true = box27923_6_gram6_right := by decide +kernel

private def box27923_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram6_left.bind (run row27923Orientation.signs 18 0xb0515321502121303210928350434350213032105021213032102173b781547143713271))).map Grid.toRows)
private def box27923_6_gram7_run0 : Option (Grid 12) := box27923_6_gram7_run0Rows.map Grid.ofRows
private theorem box27923_6_gram7_run0_eq : (box27923_6_gram6_left.bind (run row27923Orientation.signs 18 0xb0515321502121303210928350434350213032105021213032102173b781547143713271)) = box27923_6_gram7_run0 := by decide +kernel

private theorem box27923_6_gram7_run : box27923_6_gram6_left.bind (run row27923Orientation.signs 18 0xb0515321502121303210928350434350213032105021213032102173b781547143713271) = box27923_6_gram7_run0 :=
  box27923_6_gram7_run0_eq

private def box27923_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram7_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27923_6_gram7_left : Option (Grid 12) := box27923_6_gram7_leftRows.map Grid.ofRows
private theorem box27923_6_gram7_left_eq : splitChild? row27923Orientation.signs box27923_6_gram7_run0 0 0 3 7 (92715742484436) false = box27923_6_gram7_left := by decide +kernel

private def box27923_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram7_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27923_6_gram7_right : Option (Grid 12) := box27923_6_gram7_rightRows.map Grid.ofRows
private theorem box27923_6_gram7_right_eq : splitChild? row27923Orientation.signs box27923_6_gram7_run0 0 0 3 7 (92715742484436) true = box27923_6_gram7_right := by decide +kernel

private def box27923_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram7_left.bind (run row27923Orientation.signs 20 0xb398b973b152b231b398b175b783b973b398b9739130b39885b7b7839783b973b0739073b7537031))).map Grid.toRows)
private def box27923_6_gram8_run0 : Option (Grid 12) := box27923_6_gram8_run0Rows.map Grid.ofRows
private theorem box27923_6_gram8_run0_eq : (box27923_6_gram7_left.bind (run row27923Orientation.signs 20 0xb398b973b152b231b398b175b783b973b398b9739130b39885b7b7839783b973b0739073b7537031)) = box27923_6_gram8_run0 := by decide +kernel

private theorem box27923_6_gram8_run : box27923_6_gram7_left.bind (run row27923Orientation.signs 20 0xb398b973b152b231b398b175b783b973b398b9739130b39885b7b7839783b973b0739073b7537031) = box27923_6_gram8_run0 :=
  box27923_6_gram8_run0_eq

private def box27923_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram8_run0 0 0 1 7 (-101574657136445) false).map Grid.toRows)
private def box27923_6_gram8_left : Option (Grid 12) := box27923_6_gram8_leftRows.map Grid.ofRows
private theorem box27923_6_gram8_left_eq : splitChild? row27923Orientation.signs box27923_6_gram8_run0 0 0 1 7 (-101574657136445) false = box27923_6_gram8_left := by decide +kernel

private def box27923_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram8_run0 0 0 1 7 (-101574657136445) true).map Grid.toRows)
private def box27923_6_gram8_right : Option (Grid 12) := box27923_6_gram8_rightRows.map Grid.ofRows
private theorem box27923_6_gram8_right_eq : splitChild? row27923Orientation.signs box27923_6_gram8_run0 0 0 1 7 (-101574657136445) true = box27923_6_gram8_right := by decide +kernel

private def box27923_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram8_left.bind (run row27923Orientation.signs 32 0x659365b263b2b3829652635282b152b132b19271b231532121306320321095b891b8b175b783b283b97385b265b2b152813232b152718541b231b3212130b175b783b2838273547182713271))).map Grid.toRows)
private def box27923_6_gram9_run0 : Option (Grid 12) := box27923_6_gram9_run0Rows.map Grid.ofRows
private theorem box27923_6_gram9_run0_eq : (box27923_6_gram8_left.bind (run row27923Orientation.signs 32 0x659365b263b2b3829652635282b152b132b19271b231532121306320321095b891b8b175b783b283b97385b265b2b152813232b152718541b231b3212130b175b783b2838273547182713271)) = box27923_6_gram9_run0 := by decide +kernel

private def box27923_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram9_run0.bind (run row27923Orientation.signs 6 0x659365b263b2b38296526352))).map Grid.toRows)
private def box27923_6_gram9_run32 : Option (Grid 12) := box27923_6_gram9_run32Rows.map Grid.ofRows
private theorem box27923_6_gram9_run32_eq : (box27923_6_gram9_run0.bind (run row27923Orientation.signs 6 0x659365b263b2b38296526352)) = box27923_6_gram9_run32 := by decide +kernel

private theorem box27923_6_gram9_run : box27923_6_gram8_left.bind (run row27923Orientation.signs 38 0x659365b263b2b3829652635282b152b132b19271b231532121306320321095b891b8b175b783b283b97385b265b2b152813232b152718541b231b3212130b175b783b2838273547182713271) = box27923_6_gram9_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0x659365b263b2b3829652635282b152b132b19271b231532121306320321095b891b8b175b783b283b97385b265b2b152813232b152718541b231b3212130b175b783b2838273547182713271 box27923_6_gram9_run0_eq (box27923_6_gram9_run32_eq)

def box27923_6_gram9 : Tree 12 := .close 38 0x659365b263b2b3829652635282b152b132b19271b231532121306320321095b891b8b175b783b283b97385b265b2b152813232b152718541b231b3212130b175b783b2838273547182713271
private theorem box27923_6_gram9_checked : box27923_6_gram9.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram9_run (by decide +kernel)

private def box27923_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram8_right.bind (run row27923Orientation.signs 32 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573b75365b250b18571b2715341632095b843b891b8b398b475b175b783b9738573917381739073b7536352b152605250b185715471537143715271b231b0317031))).map Grid.toRows)
private def box27923_6_gram10_run0 : Option (Grid 12) := box27923_6_gram10_run0Rows.map Grid.ofRows
private theorem box27923_6_gram10_run0_eq : (box27923_6_gram8_right.bind (run row27923Orientation.signs 32 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573b75365b250b18571b2715341632095b843b891b8b398b475b175b783b9738573917381739073b7536352b152605250b185715471537143715271b231b0317031)) = box27923_6_gram10_run0 := by decide +kernel

private def box27923_6_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram10_run0.bind (run row27923Orientation.signs 32 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573))).map Grid.toRows)
private def box27923_6_gram10_run32 : Option (Grid 12) := box27923_6_gram10_run32Rows.map Grid.ofRows
private theorem box27923_6_gram10_run32_eq : (box27923_6_gram10_run0.bind (run row27923Orientation.signs 32 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573)) = box27923_6_gram10_run32 := by decide +kernel

private def box27923_6_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram10_run32.bind (run row27923Orientation.signs 9 0xa154a592a192a562a2915271213095b891b8))).map Grid.toRows)
private def box27923_6_gram10_run64 : Option (Grid 12) := box27923_6_gram10_run64Rows.map Grid.ofRows
private theorem box27923_6_gram10_run64_eq : (box27923_6_gram10_run32.bind (run row27923Orientation.signs 9 0xa154a592a192a562a2915271213095b891b8)) = box27923_6_gram10_run64 := by decide +kernel

private theorem box27923_6_gram10_run : box27923_6_gram8_right.bind (run row27923Orientation.signs 73 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573b75365b250b18571b2715341632095b843b891b8b398b475b175b783b9738573917381739073b7536352b152605250b185715471537143715271b231b0317031) = box27923_6_gram10_run64 :=
  run_from_eq row27923Orientation.signs 32 41 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573b75365b250b18571b2715341632095b843b891b8b398b475b175b783b9738573917381739073b7536352b152605250b185715471537143715271b231b0317031 box27923_6_gram10_run0_eq (run_from_eq row27923Orientation.signs 32 9 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573 box27923_6_gram10_run32_eq (box27923_6_gram10_run64_eq))

def box27923_6_gram10 : Tree 12 := .close 73 0xa154a592a192a562a2915271213095b891b885b7a2b692b6b175a1948193b783b97392739173b753ba4385719471b27132715341b231965095b873b843b891b885b7b3876095b475b17565b38193b7839573b75365b250b18571b2715341632095b843b891b8b398b475b175b783b9738573917381739073b7536352b152605250b185715471537143715271b231b0317031
private theorem box27923_6_gram10_checked : box27923_6_gram10.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram8_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram10_run (by decide +kernel)

def box27923_6_gram8 : Tree 12 := .split 20 0xb398b973b152b231b398b175b783b973b398b9739130b39885b7b7839783b973b0739073b7537031 1 7 (-101574657136445) box27923_6_gram9 box27923_6_gram10
private theorem box27923_6_gram8_checked : box27923_6_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram8_run box27923_6_gram8_left_eq box27923_6_gram8_right_eq box27923_6_gram9_checked box27923_6_gram10_checked

private def box27923_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram7_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398b475b17565b39783b97395739073b753653271327032503252714031732153219580435085402130632032102173907380736352605270325032437132717031))).map Grid.toRows)
private def box27923_6_gram11_run0 : Option (Grid 12) := box27923_6_gram11_run0Rows.map Grid.ofRows
private theorem box27923_6_gram11_run0_eq : (box27923_6_gram7_right.bind (run row27923Orientation.signs 32 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398b475b17565b39783b97395739073b753653271327032503252714031732153219580435085402130632032102173907380736352605270325032437132717031)) = box27923_6_gram11_run0 := by decide +kernel

private def box27923_6_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram11_run0.bind (run row27923Orientation.signs 22 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398))).map Grid.toRows)
private def box27923_6_gram11_run32 : Option (Grid 12) := box27923_6_gram11_run32Rows.map Grid.ofRows
private theorem box27923_6_gram11_run32_eq : (box27923_6_gram11_run0.bind (run row27923Orientation.signs 22 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398)) = box27923_6_gram11_run32 := by decide +kernel

private theorem box27923_6_gram11_run : box27923_6_gram7_right.bind (run row27923Orientation.signs 54 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398b475b17565b39783b97395739073b753653271327032503252714031732153219580435085402130632032102173907380736352605270325032437132717031) = box27923_6_gram11_run32 :=
  run_from_eq row27923Orientation.signs 32 22 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398b475b17565b39783b97395739073b753653271327032503252714031732153219580435085402130632032102173907380736352605270325032437132717031 box27923_6_gram11_run0_eq (box27923_6_gram11_run32_eq)

def box27923_6_gram11 : Tree 12 := .close 54 0x926596a465b364b3928395738273b45343726352b4815471437152714251732153219470965021303210b398b475b17565b39783b97395739073b753653271327032503252714031732153219580435085402130632032102173907380736352605270325032437132717031
private theorem box27923_6_gram11_checked : box27923_6_gram11.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram7_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram11_run (by decide +kernel)

def box27923_6_gram7 : Tree 12 := .split 18 0xb0515321502121303210928350434350213032105021213032102173b781547143713271 3 7 (92715742484436) box27923_6_gram8 box27923_6_gram11
private theorem box27923_6_gram7_checked : box27923_6_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram7_run box27923_6_gram7_left_eq box27923_6_gram7_right_eq box27923_6_gram8_checked box27923_6_gram11_checked

private def box27923_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram6_right.bind (run row27923Orientation.signs 2 0x85415471))).map Grid.toRows)
private def box27923_6_gram12_run0 : Option (Grid 12) := box27923_6_gram12_run0Rows.map Grid.ofRows
private theorem box27923_6_gram12_run0_eq : (box27923_6_gram6_right.bind (run row27923Orientation.signs 2 0x85415471)) = box27923_6_gram12_run0 := by decide +kernel

private theorem box27923_6_gram12_run : box27923_6_gram6_right.bind (run row27923Orientation.signs 2 0x85415471) = box27923_6_gram12_run0 :=
  box27923_6_gram12_run0_eq

private def box27923_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram12_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27923_6_gram12_left : Option (Grid 12) := box27923_6_gram12_leftRows.map Grid.ofRows
private theorem box27923_6_gram12_left_eq : splitChild? row27923Orientation.signs box27923_6_gram12_run0 0 0 3 7 (92715742484436) false = box27923_6_gram12_left := by decide +kernel

private def box27923_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram12_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27923_6_gram12_right : Option (Grid 12) := box27923_6_gram12_rightRows.map Grid.ofRows
private theorem box27923_6_gram12_right_eq : splitChild? row27923Orientation.signs box27923_6_gram12_run0 0 0 3 7 (92715742484436) true = box27923_6_gram12_right := by decide +kernel

private def box27923_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram12_left.bind (run row27923Orientation.signs 15 0xb398b973b398b783b973b398b973b398b973b783978392838273b7535371))).map Grid.toRows)
private def box27923_6_gram13_run0 : Option (Grid 12) := box27923_6_gram13_run0Rows.map Grid.ofRows
private theorem box27923_6_gram13_run0_eq : (box27923_6_gram12_left.bind (run row27923Orientation.signs 15 0xb398b973b398b783b973b398b973b398b973b783978392838273b7535371)) = box27923_6_gram13_run0 := by decide +kernel

private theorem box27923_6_gram13_run : box27923_6_gram12_left.bind (run row27923Orientation.signs 15 0xb398b973b398b783b973b398b973b398b973b783978392838273b7535371) = box27923_6_gram13_run0 :=
  box27923_6_gram13_run0_eq

private def box27923_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram13_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27923_6_gram13_left : Option (Grid 12) := box27923_6_gram13_leftRows.map Grid.ofRows
private theorem box27923_6_gram13_left_eq : splitChild? row27923Orientation.signs box27923_6_gram13_run0 0 0 1 7 (-78285928836312) false = box27923_6_gram13_left := by decide +kernel

private def box27923_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram13_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27923_6_gram13_right : Option (Grid 12) := box27923_6_gram13_rightRows.map Grid.ofRows
private theorem box27923_6_gram13_right_eq : splitChild? row27923Orientation.signs box27923_6_gram13_run0 0 0 1 7 (-78285928836312) true = box27923_6_gram13_right := by decide +kernel

private def box27923_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram13_left.bind (run row27923Orientation.signs 32 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475b175a194a1848193b78397839173b753b981947184715371437132712130321073b891b8b39821974375b175b783b9739273b17391738173b753547153713271))).map Grid.toRows)
private def box27923_6_gram14_run0 : Option (Grid 12) := box27923_6_gram14_run0Rows.map Grid.ofRows
private theorem box27923_6_gram14_run0_eq : (box27923_6_gram13_left.bind (run row27923Orientation.signs 32 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475b175a194a1848193b78397839173b753b981947184715371437132712130321073b891b8b39821974375b175b783b9739273b17391738173b753547153713271)) = box27923_6_gram14_run0 := by decide +kernel

private def box27923_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram14_run0.bind (run row27923Orientation.signs 32 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475))).map Grid.toRows)
private def box27923_6_gram14_run32 : Option (Grid 12) := box27923_6_gram14_run32Rows.map Grid.ofRows
private theorem box27923_6_gram14_run32_eq : (box27923_6_gram14_run0.bind (run row27923Orientation.signs 32 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475)) = box27923_6_gram14_run32 := by decide +kernel

private def box27923_6_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram14_run32.bind (run row27923Orientation.signs 16 0xb2a6a295a574b2739273b753ba43ba62a791a391a29195714371927132715341))).map Grid.toRows)
private def box27923_6_gram14_run64 : Option (Grid 12) := box27923_6_gram14_run64Rows.map Grid.ofRows
private theorem box27923_6_gram14_run64_eq : (box27923_6_gram14_run32.bind (run row27923Orientation.signs 16 0xb2a6a295a574b2739273b753ba43ba62a791a391a29195714371927132715341)) = box27923_6_gram14_run64 := by decide +kernel

private theorem box27923_6_gram14_run : box27923_6_gram13_left.bind (run row27923Orientation.signs 80 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475b175a194a1848193b78397839173b753b981947184715371437132712130321073b891b8b39821974375b175b783b9739273b17391738173b753547153713271) = box27923_6_gram14_run64 :=
  run_from_eq row27923Orientation.signs 32 48 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475b175a194a1848193b78397839173b753b981947184715371437132712130321073b891b8b39821974375b175b783b9739273b17391738173b753547153713271 box27923_6_gram14_run0_eq (run_from_eq row27923Orientation.signs 32 16 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475 box27923_6_gram14_run32_eq (box27923_6_gram14_run64_eq))

def box27923_6_gram14 : Tree 12 := .close 80 0xb2a6a295a574b2739273b753ba43ba62a791a391a291957143719271327153412130321095b873b843b891b885b7b387a2b6b475b175a184a1748193b783b27392739173b753ba43a791a39184714371327153412130321073b891b8b398b475b175a194a1848193b78397839173b753b981947184715371437132712130321073b891b8b39821974375b175b783b9739273b17391738173b753547153713271
private theorem box27923_6_gram14_checked : box27923_6_gram14.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram14_run (by decide +kernel)

private def box27923_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram13_right.bind (run row27923Orientation.signs 32 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897b387b475b175a194a184b7839783827381738073b7538571947184715371437192717031327094b873b891b7b387b4754375b17591738173b753547153717031))).map Grid.toRows)
private def box27923_6_gram15_run0 : Option (Grid 12) := box27923_6_gram15_run0Rows.map Grid.ofRows
private theorem box27923_6_gram15_run0_eq : (box27923_6_gram13_right.bind (run row27923Orientation.signs 32 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897b387b475b175a194a184b7839783827381738073b7538571947184715371437192717031327094b873b891b7b387b4754375b17591738173b753547153717031)) = box27923_6_gram15_run0 := by decide +kernel

private def box27923_6_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram15_run0.bind (run row27923Orientation.signs 31 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897))).map Grid.toRows)
private def box27923_6_gram15_run32 : Option (Grid 12) := box27923_6_gram15_run32Rows.map Grid.ofRows
private theorem box27923_6_gram15_run32_eq : (box27923_6_gram15_run0.bind (run row27923Orientation.signs 31 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897)) = box27923_6_gram15_run32 := by decide +kernel

private theorem box27923_6_gram15_run : box27923_6_gram13_right.bind (run row27923Orientation.signs 63 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897b387b475b175a194a184b7839783827381738073b7538571947184715371437192717031327094b873b891b7b387b4754375b17591738173b753547153717031) = box27923_6_gram15_run32 :=
  run_from_eq row27923Orientation.signs 32 31 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897b387b475b175a194a184b7839783827381738073b7538571947184715371437192717031327094b873b891b7b387b4754375b17591738173b753547153717031 box27923_6_gram15_run0_eq (box27923_6_gram15_run32_eq)

def box27923_6_gram15 : Tree 12 := .close 63 0x21a991b7a2b692b6b2a6a295b175ba84a574a274a174b7839783b2739273b7534253ba43a891a791a391b9719571327153412180327095b873b891b7a897b387b475b175a194a184b7839783827381738073b7538571947184715371437192717031327094b873b891b7b387b4754375b17591738173b753547153717031
private theorem box27923_6_gram15_checked : box27923_6_gram15.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram15_run (by decide +kernel)

def box27923_6_gram13 : Tree 12 := .split 15 0xb398b973b398b783b973b398b973b398b973b783978392838273b7535371 1 7 (-78285928836312) box27923_6_gram14 box27923_6_gram15
private theorem box27923_6_gram13_checked : box27923_6_gram13.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram13_run box27923_6_gram13_left_eq box27923_6_gram13_right_eq box27923_6_gram14_checked box27923_6_gram15_checked

private def box27923_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram12_right.bind (run row27923Orientation.signs 10 0x5021213032104251213032109783928321733271))).map Grid.toRows)
private def box27923_6_gram16_run0 : Option (Grid 12) := box27923_6_gram16_run0Rows.map Grid.ofRows
private theorem box27923_6_gram16_run0_eq : (box27923_6_gram12_right.bind (run row27923Orientation.signs 10 0x5021213032104251213032109783928321733271)) = box27923_6_gram16_run0 := by decide +kernel

private theorem box27923_6_gram16_run : box27923_6_gram12_right.bind (run row27923Orientation.signs 10 0x5021213032104251213032109783928321733271) = box27923_6_gram16_run0 :=
  box27923_6_gram16_run0_eq

private def box27923_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram16_run0 0 0 1 7 (-78285928836312) false).map Grid.toRows)
private def box27923_6_gram16_left : Option (Grid 12) := box27923_6_gram16_leftRows.map Grid.ofRows
private theorem box27923_6_gram16_left_eq : splitChild? row27923Orientation.signs box27923_6_gram16_run0 0 0 1 7 (-78285928836312) false = box27923_6_gram16_left := by decide +kernel

private def box27923_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram16_run0 0 0 1 7 (-78285928836312) true).map Grid.toRows)
private def box27923_6_gram16_right : Option (Grid 12) := box27923_6_gram16_rightRows.map Grid.ofRows
private theorem box27923_6_gram16_right_eq : splitChild? row27923Orientation.signs box27923_6_gram16_run0 0 0 1 7 (-78285928836312) true = box27923_6_gram16_right := by decide +kernel

private def box27923_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram16_left.bind (run row27923Orientation.signs 27 0x65b252715321213063203210b283b2536052527153212130321050436352527143502130321021309587504385715471437182713271))).map Grid.toRows)
private def box27923_6_gram17_run0 : Option (Grid 12) := box27923_6_gram17_run0Rows.map Grid.ofRows
private theorem box27923_6_gram17_run0_eq : (box27923_6_gram16_left.bind (run row27923Orientation.signs 27 0x65b252715321213063203210b283b2536052527153212130321050436352527143502130321021309587504385715471437182713271)) = box27923_6_gram17_run0 := by decide +kernel

private theorem box27923_6_gram17_run : box27923_6_gram16_left.bind (run row27923Orientation.signs 27 0x65b252715321213063203210b283b2536052527153212130321050436352527143502130321021309587504385715471437182713271) = box27923_6_gram17_run0 :=
  box27923_6_gram17_run0_eq

private def box27923_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram17_run0 0 0 3 7 (104081561684697) false).map Grid.toRows)
private def box27923_6_gram17_left : Option (Grid 12) := box27923_6_gram17_leftRows.map Grid.ofRows
private theorem box27923_6_gram17_left_eq : splitChild? row27923Orientation.signs box27923_6_gram17_run0 0 0 3 7 (104081561684697) false = box27923_6_gram17_left := by decide +kernel

private def box27923_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram17_run0 0 0 3 7 (104081561684697) true).map Grid.toRows)
private def box27923_6_gram17_right : Option (Grid 12) := box27923_6_gram17_rightRows.map Grid.ofRows
private theorem box27923_6_gram17_right_eq : splitChild? row27923Orientation.signs box27923_6_gram17_run0 0 0 3 7 (104081561684697) true = box27923_6_gram17_right := by decide +kernel

private def box27923_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram17_left.bind (run row27923Orientation.signs 32 0xa154a592a5629562a1626152a291213061a9329792b6a574a17465b3b97396526352a79192719650b398a19465b395739273917365b2b2819471b175b7839783b973917381739073b75353717031))).map Grid.toRows)
private def box27923_6_gram18_run0 : Option (Grid 12) := box27923_6_gram18_run0Rows.map Grid.ofRows
private theorem box27923_6_gram18_run0_eq : (box27923_6_gram17_left.bind (run row27923Orientation.signs 32 0xa154a592a5629562a1626152a291213061a9329792b6a574a17465b3b97396526352a79192719650b398a19465b395739273917365b2b2819471b175b7839783b973917381739073b75353717031)) = box27923_6_gram18_run0 := by decide +kernel

private def box27923_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram18_run0.bind (run row27923Orientation.signs 7 0xa154a592a5629562a1626152a291))).map Grid.toRows)
private def box27923_6_gram18_run32 : Option (Grid 12) := box27923_6_gram18_run32Rows.map Grid.ofRows
private theorem box27923_6_gram18_run32_eq : (box27923_6_gram18_run0.bind (run row27923Orientation.signs 7 0xa154a592a5629562a1626152a291)) = box27923_6_gram18_run32 := by decide +kernel

private theorem box27923_6_gram18_run : box27923_6_gram17_left.bind (run row27923Orientation.signs 39 0xa154a592a5629562a1626152a291213061a9329792b6a574a17465b3b97396526352a79192719650b398a19465b395739273917365b2b2819471b175b7839783b973917381739073b75353717031) = box27923_6_gram18_run32 :=
  run_from_eq row27923Orientation.signs 32 7 0xa154a592a5629562a1626152a291213061a9329792b6a574a17465b3b97396526352a79192719650b398a19465b395739273917365b2b2819471b175b7839783b973917381739073b75353717031 box27923_6_gram18_run0_eq (box27923_6_gram18_run32_eq)

def box27923_6_gram18 : Tree 12 := .close 39 0xa154a592a5629562a1626152a291213061a9329792b6a574a17465b3b97396526352a79192719650b398a19465b395739273917365b2b2819471b175b7839783b973917381739073b75353717031
private theorem box27923_6_gram18_checked : box27923_6_gram18.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram18_run (by decide +kernel)

private def box27923_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram17_right.bind (run row27923Orientation.signs 26 0x926596a465b364b3928395738273b4539652635252715321965021303210b475947565b397839283957321735043635243713271))).map Grid.toRows)
private def box27923_6_gram19_run0 : Option (Grid 12) := box27923_6_gram19_run0Rows.map Grid.ofRows
private theorem box27923_6_gram19_run0_eq : (box27923_6_gram17_right.bind (run row27923Orientation.signs 26 0x926596a465b364b3928395738273b4539652635252715321965021303210b475947565b397839283957321735043635243713271)) = box27923_6_gram19_run0 := by decide +kernel

private theorem box27923_6_gram19_run : box27923_6_gram17_right.bind (run row27923Orientation.signs 26 0x926596a465b364b3928395738273b4539652635252715321965021303210b475947565b397839283957321735043635243713271) = box27923_6_gram19_run0 :=
  box27923_6_gram19_run0_eq

def box27923_6_gram19 : Tree 12 := .close 26 0x926596a465b364b3928395738273b4539652635252715321965021303210b475947565b397839283957321735043635243713271
private theorem box27923_6_gram19_checked : box27923_6_gram19.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram19_run (by decide +kernel)

def box27923_6_gram17 : Tree 12 := .split 27 0x65b252715321213063203210b283b2536052527153212130321050436352527143502130321021309587504385715471437182713271 3 7 (104081561684697) box27923_6_gram18 box27923_6_gram19
private theorem box27923_6_gram17_checked : box27923_6_gram17.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram17_run box27923_6_gram17_left_eq box27923_6_gram17_right_eq box27923_6_gram18_checked box27923_6_gram19_checked

private def box27923_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram16_right.bind (run row27923Orientation.signs 6 0x435050439587857154714371))).map Grid.toRows)
private def box27923_6_gram20_run0 : Option (Grid 12) := box27923_6_gram20_run0Rows.map Grid.ofRows
private theorem box27923_6_gram20_run0_eq : (box27923_6_gram16_right.bind (run row27923Orientation.signs 6 0x435050439587857154714371)) = box27923_6_gram20_run0 := by decide +kernel

private theorem box27923_6_gram20_run : box27923_6_gram16_right.bind (run row27923Orientation.signs 6 0x435050439587857154714371) = box27923_6_gram20_run0 :=
  box27923_6_gram20_run0_eq

private def box27923_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram20_run0 0 0 3 7 (104081561684697) false).map Grid.toRows)
private def box27923_6_gram20_left : Option (Grid 12) := box27923_6_gram20_leftRows.map Grid.ofRows
private theorem box27923_6_gram20_left_eq : splitChild? row27923Orientation.signs box27923_6_gram20_run0 0 0 3 7 (104081561684697) false = box27923_6_gram20_left := by decide +kernel

private def box27923_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram20_run0 0 0 3 7 (104081561684697) true).map Grid.toRows)
private def box27923_6_gram20_right : Option (Grid 12) := box27923_6_gram20_rightRows.map Grid.ofRows
private theorem box27923_6_gram20_right_eq : splitChild? row27923Orientation.signs box27923_6_gram20_run0 0 0 3 7 (104081561684697) true = box27923_6_gram20_right := by decide +kernel

private def box27923_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram20_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a184a574a274a174b2739273ba43a791a3918471927142713210b398b475a194b9739573917394712180b78397838273917381738073b753537143717031))).map Grid.toRows)
private def box27923_6_gram21_run0 : Option (Grid 12) := box27923_6_gram21_run0Rows.map Grid.ofRows
private theorem box27923_6_gram21_run0_eq : (box27923_6_gram20_left.bind (run row27923Orientation.signs 32 0x21a9a2b692a5a184a574a274a174b2739273ba43a791a3918471927142713210b398b475a194b9739573917394712180b78397838273917381738073b753537143717031)) = box27923_6_gram21_run0 := by decide +kernel

private def box27923_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram21_run0.bind (run row27923Orientation.signs 2 0x21a9a2b6))).map Grid.toRows)
private def box27923_6_gram21_run32 : Option (Grid 12) := box27923_6_gram21_run32Rows.map Grid.ofRows
private theorem box27923_6_gram21_run32_eq : (box27923_6_gram21_run0.bind (run row27923Orientation.signs 2 0x21a9a2b6)) = box27923_6_gram21_run32 := by decide +kernel

private theorem box27923_6_gram21_run : box27923_6_gram20_left.bind (run row27923Orientation.signs 34 0x21a9a2b692a5a184a574a274a174b2739273ba43a791a3918471927142713210b398b475a194b9739573917394712180b78397838273917381738073b753537143717031) = box27923_6_gram21_run32 :=
  run_from_eq row27923Orientation.signs 32 2 0x21a9a2b692a5a184a574a274a174b2739273ba43a791a3918471927142713210b398b475a194b9739573917394712180b78397838273917381738073b753537143717031 box27923_6_gram21_run0_eq (box27923_6_gram21_run32_eq)

def box27923_6_gram21 : Tree 12 := .close 34 0x21a9a2b692a5a184a574a274a174b2739273ba43a791a3918471927142713210b398b475a194b9739573917394712180b78397838273917381738073b753537143717031
private theorem box27923_6_gram21_checked : box27923_6_gram21.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram21_run (by decide +kernel)

private def box27923_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram20_right.bind (run row27923Orientation.signs 27 0xa2b6a2959273ba53b253a253a543a352527121303210a395a574a7912130a194a7849471847181939573917397839283537143713271))).map Grid.toRows)
private def box27923_6_gram22_run0 : Option (Grid 12) := box27923_6_gram22_run0Rows.map Grid.ofRows
private theorem box27923_6_gram22_run0_eq : (box27923_6_gram20_right.bind (run row27923Orientation.signs 27 0xa2b6a2959273ba53b253a253a543a352527121303210a395a574a7912130a194a7849471847181939573917397839283537143713271)) = box27923_6_gram22_run0 := by decide +kernel

private theorem box27923_6_gram22_run : box27923_6_gram20_right.bind (run row27923Orientation.signs 27 0xa2b6a2959273ba53b253a253a543a352527121303210a395a574a7912130a194a7849471847181939573917397839283537143713271) = box27923_6_gram22_run0 :=
  box27923_6_gram22_run0_eq

def box27923_6_gram22 : Tree 12 := .close 27 0xa2b6a2959273ba53b253a253a543a352527121303210a395a574a7912130a194a7849471847181939573917397839283537143713271
private theorem box27923_6_gram22_checked : box27923_6_gram22.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram22_run (by decide +kernel)

def box27923_6_gram20 : Tree 12 := .split 6 0x435050439587857154714371 3 7 (104081561684697) box27923_6_gram21 box27923_6_gram22
private theorem box27923_6_gram20_checked : box27923_6_gram20.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram20_run box27923_6_gram20_left_eq box27923_6_gram20_right_eq box27923_6_gram21_checked box27923_6_gram22_checked

def box27923_6_gram16 : Tree 12 := .split 10 0x5021213032104251213032109783928321733271 1 7 (-78285928836312) box27923_6_gram17 box27923_6_gram20
private theorem box27923_6_gram16_checked : box27923_6_gram16.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram12_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram16_run box27923_6_gram16_left_eq box27923_6_gram16_right_eq box27923_6_gram17_checked box27923_6_gram20_checked

def box27923_6_gram12 : Tree 12 := .split 2 0x85415471 3 7 (92715742484436) box27923_6_gram13 box27923_6_gram16
private theorem box27923_6_gram12_checked : box27923_6_gram12.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram12_run box27923_6_gram12_left_eq box27923_6_gram12_right_eq box27923_6_gram13_checked box27923_6_gram16_checked

def box27923_6_gram6 : Tree 12 := .split 0 0x0 1 7 (-89930292986378) box27923_6_gram7 box27923_6_gram12
private theorem box27923_6_gram6_checked : box27923_6_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram6_run box27923_6_gram6_left_eq box27923_6_gram6_right_eq box27923_6_gram7_checked box27923_6_gram12_checked

def box27923_6_gram4 : Tree 12 := .split 1 0x8271 3 7 (69984104083915) box27923_6_gram5 box27923_6_gram6
private theorem box27923_6_gram4_checked : box27923_6_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram4_run box27923_6_gram4_left_eq box27923_6_gram4_right_eq box27923_6_gram5_checked box27923_6_gram6_checked

private def box27923_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram3_right.bind (run row27923Orientation.signs 9 0x715454717154547171545471854171545471))).map Grid.toRows)
private def box27923_6_gram23_run0 : Option (Grid 12) := box27923_6_gram23_run0Rows.map Grid.ofRows
private theorem box27923_6_gram23_run0_eq : (box27923_6_gram3_right.bind (run row27923Orientation.signs 9 0x715454717154547171545471854171545471)) = box27923_6_gram23_run0 := by decide +kernel

private theorem box27923_6_gram23_run : box27923_6_gram3_right.bind (run row27923Orientation.signs 9 0x715454717154547171545471854171545471) = box27923_6_gram23_run0 :=
  box27923_6_gram23_run0_eq

private def box27923_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram23_run0 0 0 3 7 (69984104083915) false).map Grid.toRows)
private def box27923_6_gram23_left : Option (Grid 12) := box27923_6_gram23_leftRows.map Grid.ofRows
private theorem box27923_6_gram23_left_eq : splitChild? row27923Orientation.signs box27923_6_gram23_run0 0 0 3 7 (69984104083915) false = box27923_6_gram23_left := by decide +kernel

private def box27923_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram23_run0 0 0 3 7 (69984104083915) true).map Grid.toRows)
private def box27923_6_gram23_right : Option (Grid 12) := box27923_6_gram23_rightRows.map Grid.ofRows
private theorem box27923_6_gram23_right_eq : splitChild? row27923Orientation.signs box27923_6_gram23_run0 0 0 3 7 (69984104083915) true = box27923_6_gram23_right := by decide +kernel

private def box27923_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371))).map Grid.toRows)
private def box27923_6_gram24_run0 : Option (Grid 12) := box27923_6_gram24_run0Rows.map Grid.ofRows
private theorem box27923_6_gram24_run0_eq : (box27923_6_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371)) = box27923_6_gram24_run0 := by decide +kernel

private theorem box27923_6_gram24_run : box27923_6_gram23_left.bind (run row27923Orientation.signs 5 0xb38773b5b783b7535371) = box27923_6_gram24_run0 :=
  box27923_6_gram24_run0_eq

def box27923_6_gram24 : Tree 12 := .close 5 0xb38773b5b783b7535371
private theorem box27923_6_gram24_checked : box27923_6_gram24.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram24_run (by decide +kernel)

private def box27923_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram23_right.bind (run row27923Orientation.signs 29 0x321095b894b8b47543757154b973b7818571847154712150b175a1847154b7535043547153714371715454717154978392838273547150717031))).map Grid.toRows)
private def box27923_6_gram25_run0 : Option (Grid 12) := box27923_6_gram25_run0Rows.map Grid.ofRows
private theorem box27923_6_gram25_run0_eq : (box27923_6_gram23_right.bind (run row27923Orientation.signs 29 0x321095b894b8b47543757154b973b7818571847154712150b175a1847154b7535043547153714371715454717154978392838273547150717031)) = box27923_6_gram25_run0 := by decide +kernel

private theorem box27923_6_gram25_run : box27923_6_gram23_right.bind (run row27923Orientation.signs 29 0x321095b894b8b47543757154b973b7818571847154712150b175a1847154b7535043547153714371715454717154978392838273547150717031) = box27923_6_gram25_run0 :=
  box27923_6_gram25_run0_eq

private def box27923_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram25_run0 0 0 3 7 (92715742484436) false).map Grid.toRows)
private def box27923_6_gram25_left : Option (Grid 12) := box27923_6_gram25_leftRows.map Grid.ofRows
private theorem box27923_6_gram25_left_eq : splitChild? row27923Orientation.signs box27923_6_gram25_run0 0 0 3 7 (92715742484436) false = box27923_6_gram25_left := by decide +kernel

private def box27923_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_6_gram25_run0 0 0 3 7 (92715742484436) true).map Grid.toRows)
private def box27923_6_gram25_right : Option (Grid 12) := box27923_6_gram25_rightRows.map Grid.ofRows
private theorem box27923_6_gram25_right_eq : splitChild? row27923Orientation.signs box27923_6_gram25_run0 0 0 3 7 (92715742484436) true = box27923_6_gram25_right := by decide +kernel

private def box27923_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram25_left.bind (run row27923Orientation.signs 30 0xb2a6ba84a274b273b7534253ba43a891a791847153713271a841327073b8b387b4759175a194b78397839483957391738173b7539453537143717031))).map Grid.toRows)
private def box27923_6_gram26_run0 : Option (Grid 12) := box27923_6_gram26_run0Rows.map Grid.ofRows
private theorem box27923_6_gram26_run0_eq : (box27923_6_gram25_left.bind (run row27923Orientation.signs 30 0xb2a6ba84a274b273b7534253ba43a891a791847153713271a841327073b8b387b4759175a194b78397839483957391738173b7539453537143717031)) = box27923_6_gram26_run0 := by decide +kernel

private theorem box27923_6_gram26_run : box27923_6_gram25_left.bind (run row27923Orientation.signs 30 0xb2a6ba84a274b273b7534253ba43a891a791847153713271a841327073b8b387b4759175a194b78397839483957391738173b7539453537143717031) = box27923_6_gram26_run0 :=
  box27923_6_gram26_run0_eq

def box27923_6_gram26 : Tree 12 := .close 30 0xb2a6ba84a274b273b7534253ba43a891a791847153713271a841327073b8b387b4759175a194b78397839483957391738173b7539453537143717031
private theorem box27923_6_gram26_checked : box27923_6_gram26.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box27923_6_gram26_run (by decide +kernel)

private def box27923_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram25_right.bind (run row27923Orientation.signs 32 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394a194a784a184b9739173b753b781857194718471534140312130321094b8b398b475b17591759783b9739573917381732173b753b45342535371437132717031))).map Grid.toRows)
private def box27923_6_gram27_run0 : Option (Grid 12) := box27923_6_gram27_run0Rows.map Grid.ofRows
private theorem box27923_6_gram27_run0_eq : (box27923_6_gram25_right.bind (run row27923Orientation.signs 32 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394a194a784a184b9739173b753b781857194718471534140312130321094b8b398b475b17591759783b9739573917381732173b753b45342535371437132717031)) = box27923_6_gram27_run0 := by decide +kernel

private def box27923_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_6_gram27_run0.bind (run row27923Orientation.signs 30 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394))).map Grid.toRows)
private def box27923_6_gram27_run32 : Option (Grid 12) := box27923_6_gram27_run32Rows.map Grid.ofRows
private theorem box27923_6_gram27_run32_eq : (box27923_6_gram27_run0.bind (run row27923Orientation.signs 30 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394)) = box27923_6_gram27_run32 := by decide +kernel

private theorem box27923_6_gram27_run : box27923_6_gram25_right.bind (run row27923Orientation.signs 62 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394a194a784a184b9739173b753b781857194718471534140312130321094b8b398b475b17591759783b9739573917381732173b753b45342535371437132717031) = box27923_6_gram27_run32 :=
  run_from_eq row27923Orientation.signs 32 30 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394a194a784a184b9739173b753b781857194718471534140312130321094b8b398b475b17591759783b9739573917381732173b753b45342535371437132717031 box27923_6_gram27_run0_eq (box27923_6_gram27_run32_eq)

def box27923_6_gram27 : Tree 12 := .close 62 0x40a3a053a072a352a742a79142712130321052a93297a2b692a5a395a295a574a274a1749273b253ba43a791957192712130321095b8b398b475a394a194a784a184b9739173b753b781857194718471534140312130321094b8b398b475b17591759783b9739573917381732173b753b45342535371437132717031
private theorem box27923_6_gram27_checked : box27923_6_gram27.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box27923_6_gram27_run (by decide +kernel)

def box27923_6_gram25 : Tree 12 := .split 29 0x321095b894b8b47543757154b973b7818571847154712150b175a1847154b7535043547153714371715454717154978392838273547150717031 3 7 (92715742484436) box27923_6_gram26 box27923_6_gram27
private theorem box27923_6_gram25_checked : box27923_6_gram25.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram25_run box27923_6_gram25_left_eq box27923_6_gram25_right_eq box27923_6_gram26_checked box27923_6_gram27_checked

def box27923_6_gram23 : Tree 12 := .split 9 0x715454717154547171545471854171545471 3 7 (69984104083915) box27923_6_gram24 box27923_6_gram25
private theorem box27923_6_gram23_checked : box27923_6_gram23.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box27923_6_gram23_run box27923_6_gram23_left_eq box27923_6_gram23_right_eq box27923_6_gram24_checked box27923_6_gram25_checked

def box27923_6_gram3 : Tree 12 := .split 0 0x0 1 7 (-66641564686245) box27923_6_gram4 box27923_6_gram23
theorem box27923_6_gram3_checked : box27923_6_gram3.checkToFrom row27923Orientation.signs (fun _ => false) box27923_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box27923_6_gram3_run box27923_6_gram3_left_eq box27923_6_gram3_right_eq box27923_6_gram4_checked box27923_6_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
