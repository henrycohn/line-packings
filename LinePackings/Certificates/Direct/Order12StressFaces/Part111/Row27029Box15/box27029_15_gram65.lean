module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram55_right.bind (run row27029Orientation.signs 4 0x61b5b781b451b051))).map Grid.toRows)
private def box27029_15_gram65_run0 : Option (Grid 12) := box27029_15_gram65_run0Rows.map Grid.ofRows
private theorem box27029_15_gram65_run0_eq : (box27029_15_gram55_right.bind (run row27029Orientation.signs 4 0x61b5b781b451b051)) = box27029_15_gram65_run0 := by decide +kernel

private theorem box27029_15_gram65_run : box27029_15_gram55_right.bind (run row27029Orientation.signs 4 0x61b5b781b451b051) = box27029_15_gram65_run0 :=
  box27029_15_gram65_run0_eq

private def box27029_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram65_run0 0 0 3 11 (-46196566651279) false).map Grid.toRows)
private def box27029_15_gram65_left : Option (Grid 12) := box27029_15_gram65_leftRows.map Grid.ofRows
private theorem box27029_15_gram65_left_eq : splitChild? row27029Orientation.signs box27029_15_gram65_run0 0 0 3 11 (-46196566651279) false = box27029_15_gram65_left := by decide +kernel

private def box27029_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram65_run0 0 0 3 11 (-46196566651279) true).map Grid.toRows)
private def box27029_15_gram65_right : Option (Grid 12) := box27029_15_gram65_rightRows.map Grid.ofRows
private theorem box27029_15_gram65_right_eq : splitChild? row27029Orientation.signs box27029_15_gram65_run0 0 0 3 11 (-46196566651279) true = box27029_15_gram65_right := by decide +kernel

private theorem box27029_15_gram66_run : box27029_15_gram65_left.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram65_left :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram65_left

private def box27029_15_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram65_left 0 0 1 11 (119519207845625) false).map Grid.toRows)
private def box27029_15_gram66_left : Option (Grid 12) := box27029_15_gram66_leftRows.map Grid.ofRows
private theorem box27029_15_gram66_left_eq : splitChild? row27029Orientation.signs box27029_15_gram65_left 0 0 1 11 (119519207845625) false = box27029_15_gram66_left := by decide +kernel

private def box27029_15_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram65_left 0 0 1 11 (119519207845625) true).map Grid.toRows)
private def box27029_15_gram66_right : Option (Grid 12) := box27029_15_gram66_rightRows.map Grid.ofRows
private theorem box27029_15_gram66_right_eq : splitChild? row27029Orientation.signs box27029_15_gram65_left 0 0 1 11 (119519207845625) true = box27029_15_gram66_right := by decide +kernel

private def box27029_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram66_left.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031))).map Grid.toRows)
private def box27029_15_gram67_run0 : Option (Grid 12) := box27029_15_gram67_run0Rows.map Grid.ofRows
private theorem box27029_15_gram67_run0_eq : (box27029_15_gram66_left.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031)) = box27029_15_gram67_run0 := by decide +kernel

private theorem box27029_15_gram67_run : box27029_15_gram66_left.bind (run row27029Orientation.signs 5 0x814384b3b431b410b031) = box27029_15_gram67_run0 :=
  box27029_15_gram67_run0_eq

private def box27029_15_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram67_run0 0 0 3 11 (-54356664000118) false).map Grid.toRows)
private def box27029_15_gram67_left : Option (Grid 12) := box27029_15_gram67_leftRows.map Grid.ofRows
private theorem box27029_15_gram67_left_eq : splitChild? row27029Orientation.signs box27029_15_gram67_run0 0 0 3 11 (-54356664000118) false = box27029_15_gram67_left := by decide +kernel

private def box27029_15_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram67_run0 0 0 3 11 (-54356664000118) true).map Grid.toRows)
private def box27029_15_gram67_right : Option (Grid 12) := box27029_15_gram67_rightRows.map Grid.ofRows
private theorem box27029_15_gram67_right_eq : splitChild? row27029Orientation.signs box27029_15_gram67_run0 0 0 3 11 (-54356664000118) true = box27029_15_gram67_right := by decide +kernel

private def box27029_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram67_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253905164a9a3b873b873a5a3b495a491a4a6b3a4b3ba75a875a3b463b485b385b170b1b78164a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram68_run0 : Option (Grid 12) := box27029_15_gram68_run0Rows.map Grid.ofRows
private theorem box27029_15_gram68_run0_eq : (box27029_15_gram67_left.bind (run row27029Orientation.signs 32 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253905164a9a3b873b873a5a3b495a491a4a6b3a4b3ba75a875a3b463b485b385b170b1b78164a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031)) = box27029_15_gram68_run0 := by decide +kernel

private def box27029_15_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram68_run0.bind (run row27029Orientation.signs 24 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253))).map Grid.toRows)
private def box27029_15_gram68_run32 : Option (Grid 12) := box27029_15_gram68_run32Rows.map Grid.ofRows
private theorem box27029_15_gram68_run32_eq : (box27029_15_gram68_run0.bind (run row27029Orientation.signs 24 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253)) = box27029_15_gram68_run32 := by decide +kernel

private theorem box27029_15_gram68_run : box27029_15_gram67_left.bind (run row27029Orientation.signs 56 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253905164a9a3b873b873a5a3b495a491a4a6b3a4b3ba75a875a3b463b485b385b170b1b78164a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031) = box27029_15_gram68_run32 :=
  run_from_eq row27029Orientation.signs 32 24 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253905164a9a3b873b873a5a3b495a491a4a6b3a4b3ba75a875a3b463b485b385b170b1b78164a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031 box27029_15_gram68_run0_eq (box27029_15_gram68_run32_eq)

def box27029_15_gram68 : Tree 12 := .close 56 0x40a990b660b490a4a094a053a072b94064a990b69054a6b3a4b3b9a395a3a3b8ba75a3b460b49354b783ba53b753a253905164a9a3b873b873a5a3b495a491a4a6b3a4b3ba75a875a3b463b485b385b170b1b78164a9a4b8a3b8a3b593b484b354b381b3854354b153b150b1b431b031
private theorem box27029_15_gram68_checked : box27029_15_gram68.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram67_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram68_run (by decide +kernel)

private def box27029_15_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram67_right.bind (run row27029Orientation.signs 32 0x5094549090b660b4b9a395a3ba5364a9a3b493549054a6b395a3904395baa4b8a3b8a385ba75a875a3b493b463b485b3b95385b1b78164a9a4b8a3b893b484b354b381b38543605254b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram69_run0 : Option (Grid 12) := box27029_15_gram69_run0Rows.map Grid.ofRows
private theorem box27029_15_gram69_run0_eq : (box27029_15_gram67_right.bind (run row27029Orientation.signs 32 0x5094549090b660b4b9a395a3ba5364a9a3b493549054a6b395a3904395baa4b8a3b8a385ba75a875a3b493b463b485b3b95385b1b78164a9a4b8a3b893b484b354b381b38543605254b153b150b1b431b031)) = box27029_15_gram69_run0 := by decide +kernel

private def box27029_15_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram69_run0.bind (run row27029Orientation.signs 9 0x5094549090b660b4b9a395a3ba5364a9a3b4))).map Grid.toRows)
private def box27029_15_gram69_run32 : Option (Grid 12) := box27029_15_gram69_run32Rows.map Grid.ofRows
private theorem box27029_15_gram69_run32_eq : (box27029_15_gram69_run0.bind (run row27029Orientation.signs 9 0x5094549090b660b4b9a395a3ba5364a9a3b4)) = box27029_15_gram69_run32 := by decide +kernel

private theorem box27029_15_gram69_run : box27029_15_gram67_right.bind (run row27029Orientation.signs 41 0x5094549090b660b4b9a395a3ba5364a9a3b493549054a6b395a3904395baa4b8a3b8a385ba75a875a3b493b463b485b3b95385b1b78164a9a4b8a3b893b484b354b381b38543605254b153b150b1b431b031) = box27029_15_gram69_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0x5094549090b660b4b9a395a3ba5364a9a3b493549054a6b395a3904395baa4b8a3b8a385ba75a875a3b493b463b485b3b95385b1b78164a9a4b8a3b893b484b354b381b38543605254b153b150b1b431b031 box27029_15_gram69_run0_eq (box27029_15_gram69_run32_eq)

def box27029_15_gram69 : Tree 12 := .close 41 0x5094549090b660b4b9a395a3ba5364a9a3b493549054a6b395a3904395baa4b8a3b8a385ba75a875a3b493b463b485b3b95385b1b78164a9a4b8a3b893b484b354b381b38543605254b153b150b1b431b031
private theorem box27029_15_gram69_checked : box27029_15_gram69.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram67_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram69_run (by decide +kernel)

def box27029_15_gram67 : Tree 12 := .split 5 0x814384b3b431b410b031 3 11 (-54356664000118) box27029_15_gram68 box27029_15_gram69
private theorem box27029_15_gram67_checked : box27029_15_gram67.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram66_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram67_run box27029_15_gram67_left_eq box27029_15_gram67_right_eq box27029_15_gram68_checked box27029_15_gram69_checked

private def box27029_15_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram66_right.bind (run row27029Orientation.signs 11 0x4283325050b1b41084b3b05353b150b1b781b431b031))).map Grid.toRows)
private def box27029_15_gram70_run0 : Option (Grid 12) := box27029_15_gram70_run0Rows.map Grid.ofRows
private theorem box27029_15_gram70_run0_eq : (box27029_15_gram66_right.bind (run row27029Orientation.signs 11 0x4283325050b1b41084b3b05353b150b1b781b431b031)) = box27029_15_gram70_run0 := by decide +kernel

private theorem box27029_15_gram70_run : box27029_15_gram66_right.bind (run row27029Orientation.signs 11 0x4283325050b1b41084b3b05353b150b1b781b431b031) = box27029_15_gram70_run0 :=
  box27029_15_gram70_run0_eq

private def box27029_15_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram70_run0 0 0 3 11 (-54356664000118) false).map Grid.toRows)
private def box27029_15_gram70_left : Option (Grid 12) := box27029_15_gram70_leftRows.map Grid.ofRows
private theorem box27029_15_gram70_left_eq : splitChild? row27029Orientation.signs box27029_15_gram70_run0 0 0 3 11 (-54356664000118) false = box27029_15_gram70_left := by decide +kernel

private def box27029_15_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram70_run0 0 0 3 11 (-54356664000118) true).map Grid.toRows)
private def box27029_15_gram70_right : Option (Grid 12) := box27029_15_gram70_rightRows.map Grid.ofRows
private theorem box27029_15_gram70_right_eq : splitChild? row27029Orientation.signs box27029_15_gram70_run0 0 0 3 11 (-54356664000118) true = box27029_15_gram70_right := by decide +kernel

private def box27029_15_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram70_left.bind (run row27029Orientation.signs 32 0xba43b47174baa3b8b7a8b4a8b3a871b5a875a3b4a8b384b374b385a7ba75a8b3a4b3b783b781a3b871b573a5a875a3b4a8b385b3a4b385ba74baba75a3b4b783ba5373a5a3b4a4b3a3b873b8a3b553b1b431))).map Grid.toRows)
private def box27029_15_gram71_run0 : Option (Grid 12) := box27029_15_gram71_run0Rows.map Grid.ofRows
private theorem box27029_15_gram71_run0_eq : (box27029_15_gram70_left.bind (run row27029Orientation.signs 32 0xba43b47174baa3b8b7a8b4a8b3a871b5a875a3b4a8b384b374b385a7ba75a8b3a4b3b783b781a3b871b573a5a875a3b4a8b385b3a4b385ba74baba75a3b4b783ba5373a5a3b4a4b3a3b873b8a3b553b1b431)) = box27029_15_gram71_run0 := by decide +kernel

private def box27029_15_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram71_run0.bind (run row27029Orientation.signs 9 0xba43b47174baa3b8b7a8b4a8b3a871b5a875))).map Grid.toRows)
private def box27029_15_gram71_run32 : Option (Grid 12) := box27029_15_gram71_run32Rows.map Grid.ofRows
private theorem box27029_15_gram71_run32_eq : (box27029_15_gram71_run0.bind (run row27029Orientation.signs 9 0xba43b47174baa3b8b7a8b4a8b3a871b5a875)) = box27029_15_gram71_run32 := by decide +kernel

private theorem box27029_15_gram71_run : box27029_15_gram70_left.bind (run row27029Orientation.signs 41 0xba43b47174baa3b8b7a8b4a8b3a871b5a875a3b4a8b384b374b385a7ba75a8b3a4b3b783b781a3b871b573a5a875a3b4a8b385b3a4b385ba74baba75a3b4b783ba5373a5a3b4a4b3a3b873b8a3b553b1b431) = box27029_15_gram71_run32 :=
  run_from_eq row27029Orientation.signs 32 9 0xba43b47174baa3b8b7a8b4a8b3a871b5a875a3b4a8b384b374b385a7ba75a8b3a4b3b783b781a3b871b573a5a875a3b4a8b385b3a4b385ba74baba75a3b4b783ba5373a5a3b4a4b3a3b873b8a3b553b1b431 box27029_15_gram71_run0_eq (box27029_15_gram71_run32_eq)

def box27029_15_gram71 : Tree 12 := .close 41 0xba43b47174baa3b8b7a8b4a8b3a871b5a875a3b4a8b384b374b385a7ba75a8b3a4b3b783b781a3b871b573a5a875a3b4a8b385b3a4b385ba74baba75a3b4b783ba5373a5a3b4a4b3a3b873b8a3b553b1b431
private theorem box27029_15_gram71_checked : box27029_15_gram71.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram70_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram71_run (by decide +kernel)

private def box27029_15_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram70_right.bind (run row27029Orientation.signs 32 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b7818271218064a9a4b8a3b873b8a3b571b5ba75a87585b385b1b78182718541218065a782b381b38143804376b161b0325084b354b3605254b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram72_run0 : Option (Grid 12) := box27029_15_gram72_run0Rows.map Grid.ofRows
private theorem box27029_15_gram72_run0_eq : (box27029_15_gram70_right.bind (run row27029Orientation.signs 32 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b7818271218064a9a4b8a3b873b8a3b571b5ba75a87585b385b1b78182718541218065a782b381b38143804376b161b0325084b354b3605254b153b150b1b431b031)) = box27029_15_gram72_run0 := by decide +kernel

private def box27029_15_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram72_run0.bind (run row27029Orientation.signs 32 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b781))).map Grid.toRows)
private def box27029_15_gram72_run32 : Option (Grid 12) := box27029_15_gram72_run32Rows.map Grid.ofRows
private theorem box27029_15_gram72_run32_eq : (box27029_15_gram72_run0.bind (run row27029Orientation.signs 32 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b781)) = box27029_15_gram72_run32 := by decide +kernel

private def box27029_15_gram72_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram72_run32.bind (run row27029Orientation.signs 18 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4))).map Grid.toRows)
private def box27029_15_gram72_run64 : Option (Grid 12) := box27029_15_gram72_run64Rows.map Grid.ofRows
private theorem box27029_15_gram72_run64_eq : (box27029_15_gram72_run32.bind (run row27029Orientation.signs 18 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4)) = box27029_15_gram72_run64 := by decide +kernel

private theorem box27029_15_gram72_run : box27029_15_gram70_right.bind (run row27029Orientation.signs 82 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b7818271218064a9a4b8a3b873b8a3b571b5ba75a87585b385b1b78182718541218065a782b381b38143804376b161b0325084b354b3605254b153b150b1b431b031) = box27029_15_gram72_run64 :=
  run_from_eq row27029Orientation.signs 32 50 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b7818271218064a9a4b8a3b873b8a3b571b5ba75a87585b385b1b78182718541218065a782b381b38143804376b161b0325084b354b3605254b153b150b1b431b031 box27029_15_gram72_run0_eq (run_from_eq row27029Orientation.signs 32 18 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b781 box27029_15_gram72_run32_eq (box27029_15_gram72_run64_eq))

def box27029_15_gram72 : Tree 12 := .close 82 0x6240642064a9429660b4a694b0649254a6b364b342316350321064a942b6a3b460b495a4a6b365b3a4b3635064a9a3b8ba7563b460b4a6b365b3b7832180635064a9a3b873a5a3b4a6b365b363728271762161b02180321073a5ba75a3b463b460b4b7818271218064a9a4b8a3b873b8a3b571b5ba75a87585b385b1b78182718541218065a782b381b38143804376b161b0325084b354b3605254b153b150b1b431b031
private theorem box27029_15_gram72_checked : box27029_15_gram72.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram70_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram72_run (by decide +kernel)

def box27029_15_gram70 : Tree 12 := .split 11 0x4283325050b1b41084b3b05353b150b1b781b431b031 3 11 (-54356664000118) box27029_15_gram71 box27029_15_gram72
private theorem box27029_15_gram70_checked : box27029_15_gram70.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram66_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram70_run box27029_15_gram70_left_eq box27029_15_gram70_right_eq box27029_15_gram71_checked box27029_15_gram72_checked

def box27029_15_gram66 : Tree 12 := .split 0 0x0 1 11 (119519207845625) box27029_15_gram67 box27029_15_gram70
private theorem box27029_15_gram66_checked : box27029_15_gram66.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram65_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram66_run box27029_15_gram66_left_eq box27029_15_gram66_right_eq box27029_15_gram67_checked box27029_15_gram70_checked

private def box27029_15_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram65_right.bind (run row27029Orientation.signs 2 0x428382b3))).map Grid.toRows)
private def box27029_15_gram73_run0 : Option (Grid 12) := box27029_15_gram73_run0Rows.map Grid.ofRows
private theorem box27029_15_gram73_run0_eq : (box27029_15_gram65_right.bind (run row27029Orientation.signs 2 0x428382b3)) = box27029_15_gram73_run0 := by decide +kernel

private theorem box27029_15_gram73_run : box27029_15_gram65_right.bind (run row27029Orientation.signs 2 0x428382b3) = box27029_15_gram73_run0 :=
  box27029_15_gram73_run0_eq

private def box27029_15_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram73_run0 0 0 1 11 (119519207845625) false).map Grid.toRows)
private def box27029_15_gram73_left : Option (Grid 12) := box27029_15_gram73_leftRows.map Grid.ofRows
private theorem box27029_15_gram73_left_eq : splitChild? row27029Orientation.signs box27029_15_gram73_run0 0 0 1 11 (119519207845625) false = box27029_15_gram73_left := by decide +kernel

private def box27029_15_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram73_run0 0 0 1 11 (119519207845625) true).map Grid.toRows)
private def box27029_15_gram73_right : Option (Grid 12) := box27029_15_gram73_rightRows.map Grid.ofRows
private theorem box27029_15_gram73_right_eq : splitChild? row27029Orientation.signs box27029_15_gram73_run0 0 0 1 11 (119519207845625) true = box27029_15_gram73_right := by decide +kernel

private def box27029_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram73_left.bind (run row27029Orientation.signs 32 0x93b465b3b95363503210ba7593b465b3b953b721502121b06320321093b4b953b25321b032808043b21065a793b463b484b380b3b253605276b153b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram74_run0 : Option (Grid 12) := box27029_15_gram74_run0Rows.map Grid.ofRows
private theorem box27029_15_gram74_run0_eq : (box27029_15_gram73_left.bind (run row27029Orientation.signs 32 0x93b465b3b95363503210ba7593b465b3b953b721502121b06320321093b4b953b25321b032808043b21065a793b463b484b380b3b253605276b153b150b1b431b031)) = box27029_15_gram74_run0 := by decide +kernel

private def box27029_15_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram74_run0.bind (run row27029Orientation.signs 1 0x93b4))).map Grid.toRows)
private def box27029_15_gram74_run32 : Option (Grid 12) := box27029_15_gram74_run32Rows.map Grid.ofRows
private theorem box27029_15_gram74_run32_eq : (box27029_15_gram74_run0.bind (run row27029Orientation.signs 1 0x93b4)) = box27029_15_gram74_run32 := by decide +kernel

private theorem box27029_15_gram74_run : box27029_15_gram73_left.bind (run row27029Orientation.signs 33 0x93b465b3b95363503210ba7593b465b3b953b721502121b06320321093b4b953b25321b032808043b21065a793b463b484b380b3b253605276b153b150b1b431b031) = box27029_15_gram74_run32 :=
  run_from_eq row27029Orientation.signs 32 1 0x93b465b3b95363503210ba7593b465b3b953b721502121b06320321093b4b953b25321b032808043b21065a793b463b484b380b3b253605276b153b150b1b431b031 box27029_15_gram74_run0_eq (box27029_15_gram74_run32_eq)

private def box27029_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram74_run32 0 0 3 11 (-38036469302441) false).map Grid.toRows)
private def box27029_15_gram74_left : Option (Grid 12) := box27029_15_gram74_leftRows.map Grid.ofRows
private theorem box27029_15_gram74_left_eq : splitChild? row27029Orientation.signs box27029_15_gram74_run32 0 0 3 11 (-38036469302441) false = box27029_15_gram74_left := by decide +kernel

private def box27029_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram74_run32 0 0 3 11 (-38036469302441) true).map Grid.toRows)
private def box27029_15_gram74_right : Option (Grid 12) := box27029_15_gram74_rightRows.map Grid.ofRows
private theorem box27029_15_gram74_right_eq : splitChild? row27029Orientation.signs box27029_15_gram74_run32 0 0 3 11 (-38036469302441) true = box27029_15_gram74_right := by decide +kernel

private def box27029_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram74_left.bind (run row27029Orientation.signs 32 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180321064a9a4b8a3b5ba75a3b493b463b465b381b3b95381438043b72164b021b0635064a9a4b8a3b893b465b384b354b382b3b953b25353b150b1b431b0316350))).map Grid.toRows)
private def box27029_15_gram75_run0 : Option (Grid 12) := box27029_15_gram75_run0Rows.map Grid.ofRows
private theorem box27029_15_gram75_run0_eq : (box27029_15_gram74_left.bind (run row27029Orientation.signs 32 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180321064a9a4b8a3b5ba75a3b493b463b465b381b3b95381438043b72164b021b0635064a9a4b8a3b893b465b384b354b382b3b953b25353b150b1b431b0316350)) = box27029_15_gram75_run0 := by decide +kernel

private def box27029_15_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram75_run0.bind (run row27029Orientation.signs 32 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180))).map Grid.toRows)
private def box27029_15_gram75_run32 : Option (Grid 12) := box27029_15_gram75_run32Rows.map Grid.ofRows
private theorem box27029_15_gram75_run32_eq : (box27029_15_gram75_run0.bind (run row27029Orientation.signs 32 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180)) = box27029_15_gram75_run32 := by decide +kernel

private def box27029_15_gram75_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram75_run32.bind (run row27029Orientation.signs 4 0x95323240321042b9))).map Grid.toRows)
private def box27029_15_gram75_run64 : Option (Grid 12) := box27029_15_gram75_run64Rows.map Grid.ofRows
private theorem box27029_15_gram75_run64_eq : (box27029_15_gram75_run32.bind (run row27029Orientation.signs 4 0x95323240321042b9)) = box27029_15_gram75_run64 := by decide +kernel

private theorem box27029_15_gram75_run : box27029_15_gram74_left.bind (run row27029Orientation.signs 68 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180321064a9a4b8a3b5ba75a3b493b463b465b381b3b95381438043b72164b021b0635064a9a4b8a3b893b465b384b354b382b3b953b25353b150b1b431b0316350) = box27029_15_gram75_run64 :=
  run_from_eq row27029Orientation.signs 32 36 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180321064a9a4b8a3b5ba75a3b493b463b465b381b3b95381438043b72164b021b0635064a9a4b8a3b893b465b384b354b382b3b953b25353b150b1b431b0316350 box27029_15_gram75_run0_eq (run_from_eq row27029Orientation.signs 32 4 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180 box27029_15_gram75_run32_eq (box27029_15_gram75_run64_eq))

def box27029_15_gram75 : Tree 12 := .close 68 0x95323240321042b9528792b6b29693b4925482b3b9a395a3b963a3826352423121803210ba75a875a3b493b463b495b385b365b382b3b963a253635285b1b7818521428032802180321064a9a4b8a3b5ba75a3b493b463b465b381b3b95381438043b72164b021b0635064a9a4b8a3b893b465b384b354b382b3b953b25353b150b1b431b0316350
private theorem box27029_15_gram75_checked : box27029_15_gram75.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram74_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram75_run (by decide +kernel)

private def box27029_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram74_right.bind (run row27029Orientation.signs 32 0xb4626452b25142312130321064a932b85287a6b365b3a4b382b3ba53a3826352328021808120b210a3b8a287528785b365b354b382b380b353b1b431b0316350))).map Grid.toRows)
private def box27029_15_gram76_run0 : Option (Grid 12) := box27029_15_gram76_run0Rows.map Grid.ofRows
private theorem box27029_15_gram76_run0_eq : (box27029_15_gram74_right.bind (run row27029Orientation.signs 32 0xb4626452b25142312130321064a932b85287a6b365b3a4b382b3ba53a3826352328021808120b210a3b8a287528785b365b354b382b380b353b1b431b0316350)) = box27029_15_gram76_run0 := by decide +kernel

private theorem box27029_15_gram76_run : box27029_15_gram74_right.bind (run row27029Orientation.signs 32 0xb4626452b25142312130321064a932b85287a6b365b3a4b382b3ba53a3826352328021808120b210a3b8a287528785b365b354b382b380b353b1b431b0316350) = box27029_15_gram76_run0 :=
  box27029_15_gram76_run0_eq

def box27029_15_gram76 : Tree 12 := .close 32 0xb4626452b25142312130321064a932b85287a6b365b3a4b382b3ba53a3826352328021808120b210a3b8a287528785b365b354b382b380b353b1b431b0316350
private theorem box27029_15_gram76_checked : box27029_15_gram76.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram74_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram76_run (by decide +kernel)

def box27029_15_gram74 : Tree 12 := .split 33 0x93b465b3b95363503210ba7593b465b3b953b721502121b06320321093b4b953b25321b032808043b21065a793b463b484b380b3b253605276b153b150b1b431b031 3 11 (-38036469302441) box27029_15_gram75 box27029_15_gram76
private theorem box27029_15_gram74_checked : box27029_15_gram74.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram73_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram74_run box27029_15_gram74_left_eq box27029_15_gram74_right_eq box27029_15_gram75_checked box27029_15_gram76_checked

private def box27029_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram73_right.bind (run row27029Orientation.signs 21 0x321021b063203280321063b880438671b27121b065a771b561b584b3b253605276b150b1b781b431b031))).map Grid.toRows)
private def box27029_15_gram77_run0 : Option (Grid 12) := box27029_15_gram77_run0Rows.map Grid.ofRows
private theorem box27029_15_gram77_run0_eq : (box27029_15_gram73_right.bind (run row27029Orientation.signs 21 0x321021b063203280321063b880438671b27121b065a771b561b584b3b253605276b150b1b781b431b031)) = box27029_15_gram77_run0 := by decide +kernel

private theorem box27029_15_gram77_run : box27029_15_gram73_right.bind (run row27029Orientation.signs 21 0x321021b063203280321063b880438671b27121b065a771b561b584b3b253605276b150b1b781b431b031) = box27029_15_gram77_run0 :=
  box27029_15_gram77_run0_eq

private def box27029_15_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram77_run0 0 0 3 11 (-38036469302441) false).map Grid.toRows)
private def box27029_15_gram77_left : Option (Grid 12) := box27029_15_gram77_leftRows.map Grid.ofRows
private theorem box27029_15_gram77_left_eq : splitChild? row27029Orientation.signs box27029_15_gram77_run0 0 0 3 11 (-38036469302441) false = box27029_15_gram77_left := by decide +kernel

private def box27029_15_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram77_run0 0 0 3 11 (-38036469302441) true).map Grid.toRows)
private def box27029_15_gram77_right : Option (Grid 12) := box27029_15_gram77_rightRows.map Grid.ofRows
private theorem box27029_15_gram77_right_eq : splitChild? row27029Orientation.signs box27029_15_gram77_run0 0 0 3 11 (-38036469302441) true = box27029_15_gram77_right := by decide +kernel

private def box27029_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram77_left.bind (run row27029Orientation.signs 32 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3a382b781827121806320321064a9a4b871b5a385ba75a87585b385b1b78182713280218081b3a253854381438043a3b884b354b382b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram78_run0 : Option (Grid 12) := box27029_15_gram78_run0Rows.map Grid.ofRows
private theorem box27029_15_gram78_run0_eq : (box27029_15_gram77_left.bind (run row27029Orientation.signs 32 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3a382b781827121806320321064a9a4b871b5a385ba75a87585b385b1b78182713280218081b3a253854381438043a3b884b354b382b3b25353b150b1b431b031)) = box27029_15_gram78_run0 := by decide +kernel

private def box27029_15_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram78_run0.bind (run row27029Orientation.signs 19 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3))).map Grid.toRows)
private def box27029_15_gram78_run32 : Option (Grid 12) := box27029_15_gram78_run32Rows.map Grid.ofRows
private theorem box27029_15_gram78_run32_eq : (box27029_15_gram78_run0.bind (run row27029Orientation.signs 19 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3)) = box27029_15_gram78_run32 := by decide +kernel

private theorem box27029_15_gram78_run : box27029_15_gram77_left.bind (run row27029Orientation.signs 51 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3a382b781827121806320321064a9a4b871b5a385ba75a87585b385b1b78182713280218081b3a253854381438043a3b884b354b382b3b25353b150b1b431b031) = box27029_15_gram78_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3a382b781827121806320321064a9a4b871b5a385ba75a87585b385b1b78182713280218081b3a253854381438043a3b884b354b382b3b25353b150b1b431b031 box27029_15_gram78_run0_eq (box27029_15_gram78_run32_eq)

def box27029_15_gram78 : Tree 12 := .close 51 0x42b664b3b253635242312180321064a9a6b365b3a4b3827121806350a3b8ba75a3b463b465b3a382b781827121806320321064a9a4b871b5a385ba75a87585b385b1b78182713280218081b3a253854381438043a3b884b354b382b3b25353b150b1b431b031
private theorem box27029_15_gram78_checked : box27029_15_gram78.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram77_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram78_run (by decide +kernel)

private def box27029_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram77_right.bind (run row27029Orientation.signs 32 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a382635221803210a3b85287a3b5a285ba7565b382b381438043b72121b0328063506320b21063b832b8528785b365b384b382b380b3b283b253605253b150b1b431b031))).map Grid.toRows)
private def box27029_15_gram79_run0 : Option (Grid 12) := box27029_15_gram79_run0Rows.map Grid.ofRows
private theorem box27029_15_gram79_run0_eq : (box27029_15_gram77_right.bind (run row27029Orientation.signs 32 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a382635221803210a3b85287a3b5a285ba7565b382b381438043b72121b0328063506320b21063b832b8528785b365b384b382b380b3b283b253605253b150b1b431b031)) = box27029_15_gram79_run0 := by decide +kernel

private def box27029_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram79_run0.bind (run row27029Orientation.signs 17 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a3826352))).map Grid.toRows)
private def box27029_15_gram79_run32 : Option (Grid 12) := box27029_15_gram79_run32Rows.map Grid.ofRows
private theorem box27029_15_gram79_run32_eq : (box27029_15_gram79_run0.bind (run row27029Orientation.signs 17 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a3826352)) = box27029_15_gram79_run32 := by decide +kernel

private theorem box27029_15_gram79_run : box27029_15_gram77_right.bind (run row27029Orientation.signs 49 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a382635221803210a3b85287a3b5a285ba7565b382b381438043b72121b0328063506320b21063b832b8528785b365b384b382b380b3b283b253605253b150b1b431b031) = box27029_15_gram79_run32 :=
  run_from_eq row27029Orientation.signs 32 17 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a382635221803210a3b85287a3b5a285ba7565b382b381438043b72121b0328063506320b21063b832b8528785b365b384b382b380b3b283b253605253b150b1b431b031 box27029_15_gram79_run0_eq (box27029_15_gram79_run32_eq)

def box27029_15_gram79 : Tree 12 := .close 49 0x329693b463b492b4b96464b363524231321064a95287a6b365b3a4b382b3a382635221803210a3b85287a3b5a285ba7565b382b381438043b72121b0328063506320b21063b832b8528785b365b384b382b380b3b283b253605253b150b1b431b031
private theorem box27029_15_gram79_checked : box27029_15_gram79.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram77_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram79_run (by decide +kernel)

def box27029_15_gram77 : Tree 12 := .split 21 0x321021b063203280321063b880438671b27121b065a771b561b584b3b253605276b150b1b781b431b031 3 11 (-38036469302441) box27029_15_gram78 box27029_15_gram79
private theorem box27029_15_gram77_checked : box27029_15_gram77.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram73_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram77_run box27029_15_gram77_left_eq box27029_15_gram77_right_eq box27029_15_gram78_checked box27029_15_gram79_checked

def box27029_15_gram73 : Tree 12 := .split 2 0x428382b3 1 11 (119519207845625) box27029_15_gram74 box27029_15_gram77
private theorem box27029_15_gram73_checked : box27029_15_gram73.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram65_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram73_run box27029_15_gram73_left_eq box27029_15_gram73_right_eq box27029_15_gram74_checked box27029_15_gram77_checked

def box27029_15_gram65 : Tree 12 := .split 4 0x61b5b781b451b051 3 11 (-46196566651279) box27029_15_gram66 box27029_15_gram73
theorem box27029_15_gram65_checked : box27029_15_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram55_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram65_run box27029_15_gram65_left_eq box27029_15_gram65_right_eq box27029_15_gram66_checked box27029_15_gram73_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
