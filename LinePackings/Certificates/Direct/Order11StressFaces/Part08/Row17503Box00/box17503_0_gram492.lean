module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box00.Bounds

/-! # Gram checks for row 17503 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_0_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram491_left.bind (run row17503Orientation.signs 6 0x82a5a28591a4a94182a591a8))).map Grid.toRows)
private def box17503_0_gram492_run0 : Option (Grid 11) := box17503_0_gram492_run0Rows.map Grid.ofRows
private theorem box17503_0_gram492_run0_eq : (box17503_0_gram491_left.bind (run row17503Orientation.signs 6 0x82a5a28591a4a94182a591a8)) = box17503_0_gram492_run0 := by decide +kernel

private theorem box17503_0_gram492_run : box17503_0_gram491_left.bind (run row17503Orientation.signs 6 0x82a5a28591a4a94182a591a8) = box17503_0_gram492_run0 :=
  box17503_0_gram492_run0_eq

private def box17503_0_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram492_run0 0 0 1 8 (136969496547151) false).map Grid.toRows)
private def box17503_0_gram492_left : Option (Grid 11) := box17503_0_gram492_leftRows.map Grid.ofRows
private theorem box17503_0_gram492_left_eq : splitChild? row17503Orientation.signs box17503_0_gram492_run0 0 0 1 8 (136969496547151) false = box17503_0_gram492_left := by decide +kernel

private def box17503_0_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram492_run0 0 0 1 8 (136969496547151) true).map Grid.toRows)
private def box17503_0_gram492_right : Option (Grid 11) := box17503_0_gram492_rightRows.map Grid.ofRows
private theorem box17503_0_gram492_right_eq : splitChild? row17503Orientation.signs box17503_0_gram492_run0 0 0 1 8 (136969496547151) true = box17503_0_gram492_right := by decide +kernel

private def box17503_0_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram492_left.bind (run row17503Orientation.signs 3 0x91a4a9818031))).map Grid.toRows)
private def box17503_0_gram493_run0 : Option (Grid 11) := box17503_0_gram493_run0Rows.map Grid.ofRows
private theorem box17503_0_gram493_run0_eq : (box17503_0_gram492_left.bind (run row17503Orientation.signs 3 0x91a4a9818031)) = box17503_0_gram493_run0 := by decide +kernel

private theorem box17503_0_gram493_run : box17503_0_gram492_left.bind (run row17503Orientation.signs 3 0x91a4a9818031) = box17503_0_gram493_run0 :=
  box17503_0_gram493_run0_eq

private def box17503_0_gram493_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram493_run0 0 0 1 10 (168634836135957) false).map Grid.toRows)
private def box17503_0_gram493_left : Option (Grid 11) := box17503_0_gram493_leftRows.map Grid.ofRows
private theorem box17503_0_gram493_left_eq : splitChild? row17503Orientation.signs box17503_0_gram493_run0 0 0 1 10 (168634836135957) false = box17503_0_gram493_left := by decide +kernel

private def box17503_0_gram493_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram493_run0 0 0 1 10 (168634836135957) true).map Grid.toRows)
private def box17503_0_gram493_right : Option (Grid 11) := box17503_0_gram493_rightRows.map Grid.ofRows
private theorem box17503_0_gram493_right_eq : splitChild? row17503Orientation.signs box17503_0_gram493_run0 0 0 1 10 (168634836135957) true = box17503_0_gram493_right := by decide +kernel

private def box17503_0_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram493_left.bind (run row17503Orientation.signs 5 0x53a8a38591a4a371a941))).map Grid.toRows)
private def box17503_0_gram494_run0 : Option (Grid 11) := box17503_0_gram494_run0Rows.map Grid.ofRows
private theorem box17503_0_gram494_run0_eq : (box17503_0_gram493_left.bind (run row17503Orientation.signs 5 0x53a8a38591a4a371a941)) = box17503_0_gram494_run0 := by decide +kernel

private theorem box17503_0_gram494_run : box17503_0_gram493_left.bind (run row17503Orientation.signs 5 0x53a8a38591a4a371a941) = box17503_0_gram494_run0 :=
  box17503_0_gram494_run0_eq

private def box17503_0_gram494_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram494_run0 0 0 8 10 (-168634836135958) false).map Grid.toRows)
private def box17503_0_gram494_left : Option (Grid 11) := box17503_0_gram494_leftRows.map Grid.ofRows
private theorem box17503_0_gram494_left_eq : splitChild? row17503Orientation.signs box17503_0_gram494_run0 0 0 8 10 (-168634836135958) false = box17503_0_gram494_left := by decide +kernel

private def box17503_0_gram494_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram494_run0 0 0 8 10 (-168634836135958) true).map Grid.toRows)
private def box17503_0_gram494_right : Option (Grid 11) := box17503_0_gram494_rightRows.map Grid.ofRows
private theorem box17503_0_gram494_right_eq : splitChild? row17503Orientation.signs box17503_0_gram494_run0 0 0 8 10 (-168634836135958) true = box17503_0_gram494_right := by decide +kernel

private def box17503_0_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram494_left.bind (run row17503Orientation.signs 8 0x408554a350438491a391439193814081a941803181a953a891a8a38591a484a1a981))).map Grid.toRows)
private def box17503_0_gram495_run0 : Option (Grid 11) := box17503_0_gram495_run0Rows.map Grid.ofRows
private theorem box17503_0_gram495_run0_eq : (box17503_0_gram494_left.bind (run row17503Orientation.signs 8 0x408554a350438491a391439193814081a941803181a953a891a8a38591a484a1a981)) = box17503_0_gram495_run0 := by decide +kernel

private def box17503_0_gram495_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram495_run0.bind (run row17503Orientation.signs 8 0x408554a350438491a391439193814081a941))).map Grid.toRows)
private def box17503_0_gram495_run8 : Option (Grid 11) := box17503_0_gram495_run8Rows.map Grid.ofRows
private theorem box17503_0_gram495_run8_eq : (box17503_0_gram495_run0.bind (run row17503Orientation.signs 8 0x408554a350438491a391439193814081a941)) = box17503_0_gram495_run8 := by decide +kernel

private def box17503_0_gram495_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram495_run8.bind (run row17503Orientation.signs 1 0x4085))).map Grid.toRows)
private def box17503_0_gram495_run16 : Option (Grid 11) := box17503_0_gram495_run16Rows.map Grid.ofRows
private theorem box17503_0_gram495_run16_eq : (box17503_0_gram495_run8.bind (run row17503Orientation.signs 1 0x4085)) = box17503_0_gram495_run16 := by decide +kernel

private theorem box17503_0_gram495_run : box17503_0_gram494_left.bind (run row17503Orientation.signs 17 0x408554a350438491a391439193814081a941803181a953a891a8a38591a484a1a981) = box17503_0_gram495_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x408554a350438491a391439193814081a941803181a953a891a8a38591a484a1a981 box17503_0_gram495_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x408554a350438491a391439193814081a941 box17503_0_gram495_run8_eq (box17503_0_gram495_run16_eq))

def box17503_0_gram495 : Tree 11 := .close 17 0x408554a350438491a391439193814081a941803181a953a891a8a38591a484a1a981
private theorem box17503_0_gram495_checked : box17503_0_gram495.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram494_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram495_run (by decide +kernel)

private def box17503_0_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram494_right.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_0_gram496_run0 : Option (Grid 11) := box17503_0_gram496_run0Rows.map Grid.ofRows
private theorem box17503_0_gram496_run0_eq : (box17503_0_gram494_right.bind (run row17503Orientation.signs 1 0xa285)) = box17503_0_gram496_run0 := by decide +kernel

private theorem box17503_0_gram496_run : box17503_0_gram494_right.bind (run row17503Orientation.signs 1 0xa285) = box17503_0_gram496_run0 :=
  box17503_0_gram496_run0_eq

private def box17503_0_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram496_run0 0 0 1 8 (115529923599779) false).map Grid.toRows)
private def box17503_0_gram496_left : Option (Grid 11) := box17503_0_gram496_leftRows.map Grid.ofRows
private theorem box17503_0_gram496_left_eq : splitChild? row17503Orientation.signs box17503_0_gram496_run0 0 0 1 8 (115529923599779) false = box17503_0_gram496_left := by decide +kernel

private def box17503_0_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_0_gram496_run0 0 0 1 8 (115529923599779) true).map Grid.toRows)
private def box17503_0_gram496_right : Option (Grid 11) := box17503_0_gram496_rightRows.map Grid.ofRows
private theorem box17503_0_gram496_right_eq : splitChild? row17503Orientation.signs box17503_0_gram496_run0 0 0 1 8 (115529923599779) true = box17503_0_gram496_right := by decide +kernel

private def box17503_0_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram496_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858231a3213210a98193812180))).map Grid.toRows)
private def box17503_0_gram497_run0 : Option (Grid 11) := box17503_0_gram497_run0Rows.map Grid.ofRows
private theorem box17503_0_gram497_run0_eq : (box17503_0_gram496_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858231a3213210a98193812180)) = box17503_0_gram497_run0 := by decide +kernel

private def box17503_0_gram497_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram497_run0.bind (run row17503Orientation.signs 2 0x312032a9))).map Grid.toRows)
private def box17503_0_gram497_run8 : Option (Grid 11) := box17503_0_gram497_run8Rows.map Grid.ofRows
private theorem box17503_0_gram497_run8_eq : (box17503_0_gram497_run0.bind (run row17503Orientation.signs 2 0x312032a9)) = box17503_0_gram497_run8 := by decide +kernel

private theorem box17503_0_gram497_run : box17503_0_gram496_left.bind (run row17503Orientation.signs 10 0x312032a921a9a2858231a3213210a98193812180) = box17503_0_gram497_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x312032a921a9a2858231a3213210a98193812180 box17503_0_gram497_run0_eq (box17503_0_gram497_run8_eq)

def box17503_0_gram497 : Tree 11 := .close 10 0x312032a921a9a2858231a3213210a98193812180
private theorem box17503_0_gram497_checked : box17503_0_gram497.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram496_left = true :=
  Tree.checkToFrom_close_eq box17503_0_gram497_run (by decide +kernel)

private def box17503_0_gram498_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram496_right.bind (run row17503Orientation.signs 8 0x729172617251213032a961a95198619495a397a197819381a371a94164a975a853a891a891a4718387a1a981))).map Grid.toRows)
private def box17503_0_gram498_run0 : Option (Grid 11) := box17503_0_gram498_run0Rows.map Grid.ofRows
private theorem box17503_0_gram498_run0_eq : (box17503_0_gram496_right.bind (run row17503Orientation.signs 8 0x729172617251213032a961a95198619495a397a197819381a371a94164a975a853a891a891a4718387a1a981)) = box17503_0_gram498_run0 := by decide +kernel

private def box17503_0_gram498_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram498_run0.bind (run row17503Orientation.signs 8 0x729172617251213032a961a95198619495a397a197819381a371a941))).map Grid.toRows)
private def box17503_0_gram498_run8 : Option (Grid 11) := box17503_0_gram498_run8Rows.map Grid.ofRows
private theorem box17503_0_gram498_run8_eq : (box17503_0_gram498_run0.bind (run row17503Orientation.signs 8 0x729172617251213032a961a95198619495a397a197819381a371a941)) = box17503_0_gram498_run8 := by decide +kernel

private def box17503_0_gram498_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram498_run8.bind (run row17503Orientation.signs 6 0x729172617251213032a961a9))).map Grid.toRows)
private def box17503_0_gram498_run16 : Option (Grid 11) := box17503_0_gram498_run16Rows.map Grid.ofRows
private theorem box17503_0_gram498_run16_eq : (box17503_0_gram498_run8.bind (run row17503Orientation.signs 6 0x729172617251213032a961a9)) = box17503_0_gram498_run16 := by decide +kernel

private theorem box17503_0_gram498_run : box17503_0_gram496_right.bind (run row17503Orientation.signs 22 0x729172617251213032a961a95198619495a397a197819381a371a94164a975a853a891a891a4718387a1a981) = box17503_0_gram498_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x729172617251213032a961a95198619495a397a197819381a371a94164a975a853a891a891a4718387a1a981 box17503_0_gram498_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x729172617251213032a961a95198619495a397a197819381a371a941 box17503_0_gram498_run8_eq (box17503_0_gram498_run16_eq))

def box17503_0_gram498 : Tree 11 := .close 22 0x729172617251213032a961a95198619495a397a197819381a371a94164a975a853a891a891a4718387a1a981
private theorem box17503_0_gram498_checked : box17503_0_gram498.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram496_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram498_run (by decide +kernel)

def box17503_0_gram496 : Tree 11 := .split 1 0xa285 1 8 (115529923599779) box17503_0_gram497 box17503_0_gram498
private theorem box17503_0_gram496_checked : box17503_0_gram496.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram494_right = true :=
  Tree.checkToFrom_split_eq box17503_0_gram496_run box17503_0_gram496_left_eq box17503_0_gram496_right_eq box17503_0_gram497_checked box17503_0_gram498_checked

def box17503_0_gram494 : Tree 11 := .split 5 0x53a8a38591a4a371a941 8 10 (-168634836135958) box17503_0_gram495 box17503_0_gram496
private theorem box17503_0_gram494_checked : box17503_0_gram494.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram493_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram494_run box17503_0_gram494_left_eq box17503_0_gram494_right_eq box17503_0_gram495_checked box17503_0_gram496_checked

private def box17503_0_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram493_right.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a953a891a882a5a28591a4a981a841a341))).map Grid.toRows)
private def box17503_0_gram499_run0 : Option (Grid 11) := box17503_0_gram499_run0Rows.map Grid.ofRows
private theorem box17503_0_gram499_run0_eq : (box17503_0_gram493_right.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a953a891a882a5a28591a4a981a841a341)) = box17503_0_gram499_run0 := by decide +kernel

private def box17503_0_gram499_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram499_run0.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a9))).map Grid.toRows)
private def box17503_0_gram499_run8 : Option (Grid 11) := box17503_0_gram499_run8Rows.map Grid.ofRows
private theorem box17503_0_gram499_run8_eq : (box17503_0_gram499_run0.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a9)) = box17503_0_gram499_run8 := by decide +kernel

private def box17503_0_gram499_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram499_run8.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3))).map Grid.toRows)
private def box17503_0_gram499_run16 : Option (Grid 11) := box17503_0_gram499_run16Rows.map Grid.ofRows
private theorem box17503_0_gram499_run16_eq : (box17503_0_gram499_run8.bind (run row17503Orientation.signs 8 0x321021a932a5a385a194538454a392a3)) = box17503_0_gram499_run16 := by decide +kernel

private theorem box17503_0_gram499_run : box17503_0_gram493_right.bind (run row17503Orientation.signs 24 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a953a891a882a5a28591a4a981a841a341) = box17503_0_gram499_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a953a891a882a5a28591a4a981a841a341 box17503_0_gram499_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a9 box17503_0_gram499_run8_eq (box17503_0_gram499_run16_eq))

def box17503_0_gram499 : Tree 11 := .close 24 0x321021a932a5a385a194538454a392a3a2938491a39143919381a941218081a953a891a882a5a28591a4a981a841a341
private theorem box17503_0_gram499_checked : box17503_0_gram499.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram493_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram499_run (by decide +kernel)

def box17503_0_gram493 : Tree 11 := .split 3 0x91a4a9818031 1 10 (168634836135957) box17503_0_gram494 box17503_0_gram499
private theorem box17503_0_gram493_checked : box17503_0_gram493.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram492_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram493_run box17503_0_gram493_left_eq box17503_0_gram493_right_eq box17503_0_gram494_checked box17503_0_gram499_checked

private def box17503_0_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_0_gram492_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_0_gram500_run0 : Option (Grid 11) := box17503_0_gram500_run0Rows.map Grid.ofRows
private theorem box17503_0_gram500_run0_eq : (box17503_0_gram492_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_0_gram500_run0 := by decide +kernel

private theorem box17503_0_gram500_run : box17503_0_gram492_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_0_gram500_run0 :=
  box17503_0_gram500_run0_eq

def box17503_0_gram500 : Tree 11 := .close 1 0xa081
private theorem box17503_0_gram500_checked : box17503_0_gram500.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram492_right = true :=
  Tree.checkToFrom_close_eq box17503_0_gram500_run (by decide +kernel)

def box17503_0_gram492 : Tree 11 := .split 6 0x82a5a28591a4a94182a591a8 1 8 (136969496547151) box17503_0_gram493 box17503_0_gram500
theorem box17503_0_gram492_checked : box17503_0_gram492.checkToFrom row17503Orientation.signs (fun _ => false) box17503_0_gram491_left = true :=
  Tree.checkToFrom_split_eq box17503_0_gram492_run box17503_0_gram492_left_eq box17503_0_gram492_right_eq box17503_0_gram493_checked box17503_0_gram500_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
