module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box01.Bounds

/-! # Gram checks for row 17503 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_1_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram531_left.bind (run row17503Orientation.signs 3 0x82a591a8a285))).map Grid.toRows)
private def box17503_1_gram532_run0 : Option (Grid 11) := box17503_1_gram532_run0Rows.map Grid.ofRows
private theorem box17503_1_gram532_run0_eq : (box17503_1_gram531_left.bind (run row17503Orientation.signs 3 0x82a591a8a285)) = box17503_1_gram532_run0 := by decide +kernel

private theorem box17503_1_gram532_run : box17503_1_gram531_left.bind (run row17503Orientation.signs 3 0x82a591a8a285) = box17503_1_gram532_run0 :=
  box17503_1_gram532_run0_eq

private def box17503_1_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram532_run0 0 0 1 8 (136741975512755) false).map Grid.toRows)
private def box17503_1_gram532_left : Option (Grid 11) := box17503_1_gram532_leftRows.map Grid.ofRows
private theorem box17503_1_gram532_left_eq : splitChild? row17503Orientation.signs box17503_1_gram532_run0 0 0 1 8 (136741975512755) false = box17503_1_gram532_left := by decide +kernel

private def box17503_1_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram532_run0 0 0 1 8 (136741975512755) true).map Grid.toRows)
private def box17503_1_gram532_right : Option (Grid 11) := box17503_1_gram532_rightRows.map Grid.ofRows
private theorem box17503_1_gram532_right_eq : splitChild? row17503Orientation.signs box17503_1_gram532_run0 0 0 1 8 (136741975512755) true = box17503_1_gram532_right := by decide +kernel

private def box17503_1_gram533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram532_left.bind (run row17503Orientation.signs 8 0x938153a8a38591a46194a98053a89081a371903191a4718387a1a98193818031))).map Grid.toRows)
private def box17503_1_gram533_run0 : Option (Grid 11) := box17503_1_gram533_run0Rows.map Grid.ofRows
private theorem box17503_1_gram533_run0_eq : (box17503_1_gram532_left.bind (run row17503Orientation.signs 8 0x938153a8a38591a46194a98053a89081a371903191a4718387a1a98193818031)) = box17503_1_gram533_run0 := by decide +kernel

private def box17503_1_gram533_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram533_run0.bind (run row17503Orientation.signs 8 0x938153a8a38591a46194a98053a89081))).map Grid.toRows)
private def box17503_1_gram533_run8 : Option (Grid 11) := box17503_1_gram533_run8Rows.map Grid.ofRows
private theorem box17503_1_gram533_run8_eq : (box17503_1_gram533_run0.bind (run row17503Orientation.signs 8 0x938153a8a38591a46194a98053a89081)) = box17503_1_gram533_run8 := by decide +kernel

private theorem box17503_1_gram533_run : box17503_1_gram532_left.bind (run row17503Orientation.signs 16 0x938153a8a38591a46194a98053a89081a371903191a4718387a1a98193818031) = box17503_1_gram533_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x938153a8a38591a46194a98053a89081a371903191a4718387a1a98193818031 box17503_1_gram533_run0_eq (box17503_1_gram533_run8_eq)

private def box17503_1_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram533_run8 0 0 1 10 (169159435637610) false).map Grid.toRows)
private def box17503_1_gram533_left : Option (Grid 11) := box17503_1_gram533_leftRows.map Grid.ofRows
private theorem box17503_1_gram533_left_eq : splitChild? row17503Orientation.signs box17503_1_gram533_run8 0 0 1 10 (169159435637610) false = box17503_1_gram533_left := by decide +kernel

private def box17503_1_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram533_run8 0 0 1 10 (169159435637610) true).map Grid.toRows)
private def box17503_1_gram533_right : Option (Grid 11) := box17503_1_gram533_rightRows.map Grid.ofRows
private theorem box17503_1_gram533_right_eq : splitChild? row17503Orientation.signs box17503_1_gram533_run8 0 0 1 10 (169159435637610) true = box17503_1_gram533_right := by decide +kernel

private theorem box17503_1_gram534_run : box17503_1_gram533_left.bind (run row17503Orientation.signs 0 0x0) = box17503_1_gram533_left :=
  run_from_zero row17503Orientation.signs 0 box17503_1_gram533_left

private def box17503_1_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram533_left 0 0 8 10 (-169159435637610) false).map Grid.toRows)
private def box17503_1_gram534_left : Option (Grid 11) := box17503_1_gram534_leftRows.map Grid.ofRows
private theorem box17503_1_gram534_left_eq : splitChild? row17503Orientation.signs box17503_1_gram533_left 0 0 8 10 (-169159435637610) false = box17503_1_gram534_left := by decide +kernel

private def box17503_1_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram533_left 0 0 8 10 (-169159435637610) true).map Grid.toRows)
private def box17503_1_gram534_right : Option (Grid 11) := box17503_1_gram534_rightRows.map Grid.ofRows
private theorem box17503_1_gram534_right_eq : splitChild? row17503Orientation.signs box17503_1_gram533_left 0 0 8 10 (-169159435637610) true = box17503_1_gram534_right := by decide +kernel

private def box17503_1_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram534_left.bind (run row17503Orientation.signs 1 0x91a8))).map Grid.toRows)
private def box17503_1_gram535_run0 : Option (Grid 11) := box17503_1_gram535_run0Rows.map Grid.ofRows
private theorem box17503_1_gram535_run0_eq : (box17503_1_gram534_left.bind (run row17503Orientation.signs 1 0x91a8)) = box17503_1_gram535_run0 := by decide +kernel

private theorem box17503_1_gram535_run : box17503_1_gram534_left.bind (run row17503Orientation.signs 1 0x91a8) = box17503_1_gram535_run0 :=
  box17503_1_gram535_run0_eq

def box17503_1_gram535 : Tree 11 := .close 1 0x91a8
private theorem box17503_1_gram535_checked : box17503_1_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram535_run (by decide +kernel)

private def box17503_1_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram534_right.bind (run row17503Orientation.signs 3 0xa94182a5a285))).map Grid.toRows)
private def box17503_1_gram536_run0 : Option (Grid 11) := box17503_1_gram536_run0Rows.map Grid.ofRows
private theorem box17503_1_gram536_run0_eq : (box17503_1_gram534_right.bind (run row17503Orientation.signs 3 0xa94182a5a285)) = box17503_1_gram536_run0 := by decide +kernel

private theorem box17503_1_gram536_run : box17503_1_gram534_right.bind (run row17503Orientation.signs 3 0xa94182a5a285) = box17503_1_gram536_run0 :=
  box17503_1_gram536_run0_eq

private def box17503_1_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram536_run0 0 0 1 8 (115793971960084) false).map Grid.toRows)
private def box17503_1_gram536_left : Option (Grid 11) := box17503_1_gram536_leftRows.map Grid.ofRows
private theorem box17503_1_gram536_left_eq : splitChild? row17503Orientation.signs box17503_1_gram536_run0 0 0 1 8 (115793971960084) false = box17503_1_gram536_left := by decide +kernel

private def box17503_1_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_1_gram536_run0 0 0 1 8 (115793971960084) true).map Grid.toRows)
private def box17503_1_gram536_right : Option (Grid 11) := box17503_1_gram536_rightRows.map Grid.ofRows
private theorem box17503_1_gram536_right_eq : splitChild? row17503Orientation.signs box17503_1_gram536_run0 0 0 1 8 (115793971960084) true = box17503_1_gram536_right := by decide +kernel

private def box17503_1_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram536_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858231321093812180))).map Grid.toRows)
private def box17503_1_gram537_run0 : Option (Grid 11) := box17503_1_gram537_run0Rows.map Grid.ofRows
private theorem box17503_1_gram537_run0_eq : (box17503_1_gram536_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858231321093812180)) = box17503_1_gram537_run0 := by decide +kernel

private theorem box17503_1_gram537_run : box17503_1_gram536_left.bind (run row17503Orientation.signs 8 0x312032a921a9a2858231321093812180) = box17503_1_gram537_run0 :=
  box17503_1_gram537_run0_eq

def box17503_1_gram537 : Tree 11 := .close 8 0x312032a921a9a2858231321093812180
private theorem box17503_1_gram537_checked : box17503_1_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram536_left = true :=
  Tree.checkToFrom_close_eq box17503_1_gram537_run (by decide +kernel)

private def box17503_1_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram536_right.bind (run row17503Orientation.signs 8 0x7291978172617251213032a961a9519891a4619495a39381a371a94164a975a853a891a8718387a1a981))).map Grid.toRows)
private def box17503_1_gram538_run0 : Option (Grid 11) := box17503_1_gram538_run0Rows.map Grid.ofRows
private theorem box17503_1_gram538_run0_eq : (box17503_1_gram536_right.bind (run row17503Orientation.signs 8 0x7291978172617251213032a961a9519891a4619495a39381a371a94164a975a853a891a8718387a1a981)) = box17503_1_gram538_run0 := by decide +kernel

private def box17503_1_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram538_run0.bind (run row17503Orientation.signs 8 0x7291978172617251213032a961a9519891a4619495a39381a371))).map Grid.toRows)
private def box17503_1_gram538_run8 : Option (Grid 11) := box17503_1_gram538_run8Rows.map Grid.ofRows
private theorem box17503_1_gram538_run8_eq : (box17503_1_gram538_run0.bind (run row17503Orientation.signs 8 0x7291978172617251213032a961a9519891a4619495a39381a371)) = box17503_1_gram538_run8 := by decide +kernel

private def box17503_1_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram538_run8.bind (run row17503Orientation.signs 5 0x72919781726172512130))).map Grid.toRows)
private def box17503_1_gram538_run16 : Option (Grid 11) := box17503_1_gram538_run16Rows.map Grid.ofRows
private theorem box17503_1_gram538_run16_eq : (box17503_1_gram538_run8.bind (run row17503Orientation.signs 5 0x72919781726172512130)) = box17503_1_gram538_run16 := by decide +kernel

private theorem box17503_1_gram538_run : box17503_1_gram536_right.bind (run row17503Orientation.signs 21 0x7291978172617251213032a961a9519891a4619495a39381a371a94164a975a853a891a8718387a1a981) = box17503_1_gram538_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x7291978172617251213032a961a9519891a4619495a39381a371a94164a975a853a891a8718387a1a981 box17503_1_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x7291978172617251213032a961a9519891a4619495a39381a371 box17503_1_gram538_run8_eq (box17503_1_gram538_run16_eq))

def box17503_1_gram538 : Tree 11 := .close 21 0x7291978172617251213032a961a9519891a4619495a39381a371a94164a975a853a891a8718387a1a981
private theorem box17503_1_gram538_checked : box17503_1_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram536_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram538_run (by decide +kernel)

def box17503_1_gram536 : Tree 11 := .split 3 0xa94182a5a285 1 8 (115793971960084) box17503_1_gram537 box17503_1_gram538
private theorem box17503_1_gram536_checked : box17503_1_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram534_right = true :=
  Tree.checkToFrom_split_eq box17503_1_gram536_run box17503_1_gram536_left_eq box17503_1_gram536_right_eq box17503_1_gram537_checked box17503_1_gram538_checked

def box17503_1_gram534 : Tree 11 := .split 0 0x0 8 10 (-169159435637610) box17503_1_gram535 box17503_1_gram536
private theorem box17503_1_gram534_checked : box17503_1_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram534_run box17503_1_gram534_left_eq box17503_1_gram534_right_eq box17503_1_gram535_checked box17503_1_gram536_checked

private def box17503_1_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram533_right.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183867387a184a140a1a981a081a371a841))).map Grid.toRows)
private def box17503_1_gram539_run0 : Option (Grid 11) := box17503_1_gram539_run0Rows.map Grid.ofRows
private theorem box17503_1_gram539_run0_eq : (box17503_1_gram533_right.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183867387a184a140a1a981a081a371a841)) = box17503_1_gram539_run0 := by decide +kernel

private def box17503_1_gram539_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram539_run0.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183))).map Grid.toRows)
private def box17503_1_gram539_run8 : Option (Grid 11) := box17503_1_gram539_run8Rows.map Grid.ofRows
private theorem box17503_1_gram539_run8_eq : (box17503_1_gram539_run0.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183)) = box17503_1_gram539_run8 := by decide +kernel

private def box17503_1_gram539_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram539_run8.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a85198))).map Grid.toRows)
private def box17503_1_gram539_run16 : Option (Grid 11) := box17503_1_gram539_run16Rows.map Grid.ofRows
private theorem box17503_1_gram539_run16_eq : (box17503_1_gram539_run8.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a85198)) = box17503_1_gram539_run16 := by decide +kernel

private def box17503_1_gram539_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram539_run16.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a081908170814081))).map Grid.toRows)
private def box17503_1_gram539_run24 : Option (Grid 11) := box17503_1_gram539_run24Rows.map Grid.ofRows
private theorem box17503_1_gram539_run24_eq : (box17503_1_gram539_run16.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a184914391729197819381a081908170814081)) = box17503_1_gram539_run24 := by decide +kernel

private def box17503_1_gram539_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram539_run24.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a18491))).map Grid.toRows)
private def box17503_1_gram539_run32 : Option (Grid 11) := box17503_1_gram539_run32Rows.map Grid.ofRows
private theorem box17503_1_gram539_run32_eq : (box17503_1_gram539_run24.bind (run row17503Orientation.signs 8 0x8064409360926082607290627062605250a18491)) = box17503_1_gram539_run32 := by decide +kernel

private def box17503_1_gram539_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram539_run32.bind (run row17503Orientation.signs 2 0x80644093))).map Grid.toRows)
private def box17503_1_gram539_run40 : Option (Grid 11) := box17503_1_gram539_run40Rows.map Grid.ofRows
private theorem box17503_1_gram539_run40_eq : (box17503_1_gram539_run32.bind (run row17503Orientation.signs 2 0x80644093)) = box17503_1_gram539_run40 := by decide +kernel

private theorem box17503_1_gram539_run : box17503_1_gram533_right.bind (run row17503Orientation.signs 42 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183867387a184a140a1a981a081a371a841) = box17503_1_gram539_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183867387a184a140a1a981a081a371a841 box17503_1_gram539_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183 box17503_1_gram539_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a85198 box17503_1_gram539_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x8064409360926082607290627062605250a184914391729197819381a081908170814081 box17503_1_gram539_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x8064409360926082607290627062605250a18491 box17503_1_gram539_run32_eq (box17503_1_gram539_run40_eq)))))

def box17503_1_gram539 : Tree 11 := .close 42 0x8064409360926082607290627062605250a184914391729197819381a0819081708140818671927180316480218081a991a8519886a782a5a28591a4608495a397837183867387a184a140a1a981a081a371a841
private theorem box17503_1_gram539_checked : box17503_1_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram533_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram539_run (by decide +kernel)

def box17503_1_gram533 : Tree 11 := .split 16 0x938153a8a38591a46194a98053a89081a371903191a4718387a1a98193818031 1 10 (169159435637610) box17503_1_gram534 box17503_1_gram539
private theorem box17503_1_gram533_checked : box17503_1_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram533_run box17503_1_gram533_left_eq box17503_1_gram533_right_eq box17503_1_gram534_checked box17503_1_gram539_checked

private def box17503_1_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_1_gram532_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_1_gram540_run0 : Option (Grid 11) := box17503_1_gram540_run0Rows.map Grid.ofRows
private theorem box17503_1_gram540_run0_eq : (box17503_1_gram532_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_1_gram540_run0 := by decide +kernel

private theorem box17503_1_gram540_run : box17503_1_gram532_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_1_gram540_run0 :=
  box17503_1_gram540_run0_eq

def box17503_1_gram540 : Tree 11 := .close 1 0xa081
private theorem box17503_1_gram540_checked : box17503_1_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram532_right = true :=
  Tree.checkToFrom_close_eq box17503_1_gram540_run (by decide +kernel)

def box17503_1_gram532 : Tree 11 := .split 3 0x82a591a8a285 1 8 (136741975512755) box17503_1_gram533 box17503_1_gram540
theorem box17503_1_gram532_checked : box17503_1_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_1_gram531_left = true :=
  Tree.checkToFrom_split_eq box17503_1_gram532_run box17503_1_gram532_left_eq box17503_1_gram532_right_eq box17503_1_gram533_checked box17503_1_gram540_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
