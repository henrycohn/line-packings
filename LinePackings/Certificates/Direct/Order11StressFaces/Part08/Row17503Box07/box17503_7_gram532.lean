module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box07.Bounds

/-! # Gram checks for row 17503 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_7_gram532_run : box17503_7_gram531_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram531_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram531_left

private def box17503_7_gram532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram531_left 0 0 1 10 (121628468289456) false).map Grid.toRows)
private def box17503_7_gram532_left : Option (Grid 11) := box17503_7_gram532_leftRows.map Grid.ofRows
private theorem box17503_7_gram532_left_eq : splitChild? row17503Orientation.signs box17503_7_gram531_left 0 0 1 10 (121628468289456) false = box17503_7_gram532_left := by decide +kernel

private def box17503_7_gram532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram531_left 0 0 1 10 (121628468289456) true).map Grid.toRows)
private def box17503_7_gram532_right : Option (Grid 11) := box17503_7_gram532_rightRows.map Grid.ofRows
private theorem box17503_7_gram532_right_eq : splitChild? row17503Orientation.signs box17503_7_gram531_left 0 0 1 10 (121628468289456) true = box17503_7_gram532_right := by decide +kernel

private theorem box17503_7_gram533_run : box17503_7_gram532_left.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram532_left :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram532_left

private def box17503_7_gram533_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram532_left 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram533_left : Option (Grid 11) := box17503_7_gram533_leftRows.map Grid.ofRows
private theorem box17503_7_gram533_left_eq : splitChild? row17503Orientation.signs box17503_7_gram532_left 0 0 8 10 (-172313925735363) false = box17503_7_gram533_left := by decide +kernel

private def box17503_7_gram533_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram532_left 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram533_right : Option (Grid 11) := box17503_7_gram533_rightRows.map Grid.ofRows
private theorem box17503_7_gram533_right_eq : splitChild? row17503Orientation.signs box17503_7_gram532_left 0 0 8 10 (-172313925735363) true = box17503_7_gram533_right := by decide +kernel

private def box17503_7_gram534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram533_left.bind (run row17503Orientation.signs 8 0xa38590a19031938191a884a1a981a081))).map Grid.toRows)
private def box17503_7_gram534_run0 : Option (Grid 11) := box17503_7_gram534_run0Rows.map Grid.ofRows
private theorem box17503_7_gram534_run0_eq : (box17503_7_gram533_left.bind (run row17503Orientation.signs 8 0xa38590a19031938191a884a1a981a081)) = box17503_7_gram534_run0 := by decide +kernel

private theorem box17503_7_gram534_run : box17503_7_gram533_left.bind (run row17503Orientation.signs 8 0xa38590a19031938191a884a1a981a081) = box17503_7_gram534_run0 :=
  box17503_7_gram534_run0_eq

private def box17503_7_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram534_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram534_left : Option (Grid 11) := box17503_7_gram534_leftRows.map Grid.ofRows
private theorem box17503_7_gram534_left_eq : splitChild? row17503Orientation.signs box17503_7_gram534_run0 0 0 1 8 (123978338667382) false = box17503_7_gram534_left := by decide +kernel

private def box17503_7_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram534_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram534_right : Option (Grid 11) := box17503_7_gram534_rightRows.map Grid.ofRows
private theorem box17503_7_gram534_right_eq : splitChild? row17503Orientation.signs box17503_7_gram534_run0 0 0 1 8 (123978338667382) true = box17503_7_gram534_right := by decide +kernel

private def box17503_7_gram535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram534_left.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a980321074a12180748387a184a1438190818031))).map Grid.toRows)
private def box17503_7_gram535_run0 : Option (Grid 11) := box17503_7_gram535_run0Rows.map Grid.ofRows
private theorem box17503_7_gram535_run0_eq : (box17503_7_gram534_left.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a980321074a12180748387a184a1438190818031)) = box17503_7_gram535_run0 := by decide +kernel

private def box17503_7_gram535_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram535_run0.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a9803210))).map Grid.toRows)
private def box17503_7_gram535_run8 : Option (Grid 11) := box17503_7_gram535_run8Rows.map Grid.ofRows
private theorem box17503_7_gram535_run8_eq : (box17503_7_gram535_run0.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a9803210)) = box17503_7_gram535_run8 := by decide +kernel

private def box17503_7_gram535_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram535_run8.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a1))).map Grid.toRows)
private def box17503_7_gram535_run16 : Option (Grid 11) := box17503_7_gram535_run16Rows.map Grid.ofRows
private theorem box17503_7_gram535_run16_eq : (box17503_7_gram535_run8.bind (run row17503Orientation.signs 8 0x217661947183872121306120321064a7729691a2a692976292a1)) = box17503_7_gram535_run16 := by decide +kernel

private def box17503_7_gram535_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram535_run16.bind (run row17503Orientation.signs 5 0x21766194718387212130))).map Grid.toRows)
private def box17503_7_gram535_run24 : Option (Grid 11) := box17503_7_gram535_run24Rows.map Grid.ofRows
private theorem box17503_7_gram535_run24_eq : (box17503_7_gram535_run16.bind (run row17503Orientation.signs 5 0x21766194718387212130)) = box17503_7_gram535_run24 := by decide +kernel

private theorem box17503_7_gram535_run : box17503_7_gram534_left.bind (run row17503Orientation.signs 29 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a980321074a12180748387a184a1438190818031) = box17503_7_gram535_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a980321074a12180748387a184a1438190818031 box17503_7_gram535_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a9803210 box17503_7_gram535_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x217661947183872121306120321064a7729691a2a692976292a1 box17503_7_gram535_run16_eq (box17503_7_gram535_run24_eq)))

def box17503_7_gram535 : Tree 11 := .close 29 0x217661947183872121306120321064a7729691a2a692976292a172a13281218082a5a2858231a980321074a12180748387a184a1438190818031
private theorem box17503_7_gram535_checked : box17503_7_gram535.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram534_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram535_run (by decide +kernel)

private def box17503_7_gram536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram534_right.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_7_gram536_run0 : Option (Grid 11) := box17503_7_gram536_run0Rows.map Grid.ofRows
private theorem box17503_7_gram536_run0_eq : (box17503_7_gram534_right.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031)) = box17503_7_gram536_run0 := by decide +kernel

private def box17503_7_gram536_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run0.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a8))).map Grid.toRows)
private def box17503_7_gram536_run8 : Option (Grid 11) := box17503_7_gram536_run8Rows.map Grid.ofRows
private theorem box17503_7_gram536_run8_eq : (box17503_7_gram536_run0.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a8)) = box17503_7_gram536_run8 := by decide +kernel

private def box17503_7_gram536_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run8.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a3))).map Grid.toRows)
private def box17503_7_gram536_run16 : Option (Grid 11) := box17503_7_gram536_run16Rows.map Grid.ofRows
private theorem box17503_7_gram536_run16_eq : (box17503_7_gram536_run8.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a3)) = box17503_7_gram536_run16 := by decide +kernel

private def box17503_7_gram536_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run16.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a14031))).map Grid.toRows)
private def box17503_7_gram536_run24 : Option (Grid 11) := box17503_7_gram536_run24Rows.map Grid.ofRows
private theorem box17503_7_gram536_run24_eq : (box17503_7_gram536_run16.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a14031)) = box17503_7_gram536_run24 := by decide +kernel

private def box17503_7_gram536_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run24.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a95043))).map Grid.toRows)
private def box17503_7_gram536_run32 : Option (Grid 11) := box17503_7_gram536_run32Rows.map Grid.ofRows
private theorem box17503_7_gram536_run32_eq : (box17503_7_gram536_run24.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a95043)) = box17503_7_gram536_run32 := by decide +kernel

private def box17503_7_gram536_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run32.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a9))).map Grid.toRows)
private def box17503_7_gram536_run40 : Option (Grid 11) := box17503_7_gram536_run40Rows.map Grid.ofRows
private theorem box17503_7_gram536_run40_eq : (box17503_7_gram536_run32.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a9)) = box17503_7_gram536_run40 := by decide +kernel

private def box17503_7_gram536_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run40.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a9))).map Grid.toRows)
private def box17503_7_gram536_run48 : Option (Grid 11) := box17503_7_gram536_run48Rows.map Grid.ofRows
private theorem box17503_7_gram536_run48_eq : (box17503_7_gram536_run40.bind (run row17503Orientation.signs 8 0x715275a1726151a021a061306310a21063a961a960a9)) = box17503_7_gram536_run48 := by decide +kernel

private def box17503_7_gram536_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram536_run48.bind (run row17503Orientation.signs 3 0x715275a17261))).map Grid.toRows)
private def box17503_7_gram536_run56 : Option (Grid 11) := box17503_7_gram536_run56Rows.map Grid.ofRows
private theorem box17503_7_gram536_run56_eq : (box17503_7_gram536_run48.bind (run row17503Orientation.signs 3 0x715275a17261)) = box17503_7_gram536_run56 := by decide +kernel

private theorem box17503_7_gram536_run : box17503_7_gram534_right.bind (run row17503Orientation.signs 59 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031) = box17503_7_gram536_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031 box17503_7_gram536_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a8 box17503_7_gram536_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a3 box17503_7_gram536_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a14031 box17503_7_gram536_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a95043 box17503_7_gram536_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a9 box17503_7_gram536_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x715275a1726151a021a061306310a21063a961a960a9 box17503_7_gram536_run48_eq (box17503_7_gram536_run56_eq)))))))

def box17503_7_gram536 : Tree 11 := .close 59 0x715275a1726151a021a061306310a21063a961a960a990a8a09650626052a6716571638061a960a960846052a6718671657161a9504375a1a6715198619495a354a354a1403164a961a953a8a3985198a098a69795a397a1938143819081a371a941903175a853a891a851a8718387a184a1a3818031
private theorem box17503_7_gram536_checked : box17503_7_gram536.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram534_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram536_run (by decide +kernel)

def box17503_7_gram534 : Tree 11 := .split 8 0xa38590a19031938191a884a1a981a081 1 8 (123978338667382) box17503_7_gram535 box17503_7_gram536
private theorem box17503_7_gram534_checked : box17503_7_gram534.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram533_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram534_run box17503_7_gram534_left_eq box17503_7_gram534_right_eq box17503_7_gram535_checked box17503_7_gram536_checked

private theorem box17503_7_gram537_run : box17503_7_gram533_right.bind (run row17503Orientation.signs 0 0x0) = box17503_7_gram533_right :=
  run_from_zero row17503Orientation.signs 0 box17503_7_gram533_right

private def box17503_7_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram533_right 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram537_left : Option (Grid 11) := box17503_7_gram537_leftRows.map Grid.ofRows
private theorem box17503_7_gram537_left_eq : splitChild? row17503Orientation.signs box17503_7_gram533_right 0 0 1 8 (123978338667382) false = box17503_7_gram537_left := by decide +kernel

private def box17503_7_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram533_right 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram537_right : Option (Grid 11) := box17503_7_gram537_rightRows.map Grid.ofRows
private theorem box17503_7_gram537_right_eq : splitChild? row17503Orientation.signs box17503_7_gram533_right 0 0 1 8 (123978338667382) true = box17503_7_gram537_right := by decide +kernel

private def box17503_7_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram537_left.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031))).map Grid.toRows)
private def box17503_7_gram538_run0 : Option (Grid 11) := box17503_7_gram538_run0Rows.map Grid.ofRows
private theorem box17503_7_gram538_run0_eq : (box17503_7_gram537_left.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031)) = box17503_7_gram538_run0 := by decide +kernel

private def box17503_7_gram538_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram538_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5))).map Grid.toRows)
private def box17503_7_gram538_run8 : Option (Grid 11) := box17503_7_gram538_run8Rows.map Grid.ofRows
private theorem box17503_7_gram538_run8_eq : (box17503_7_gram538_run0.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5)) = box17503_7_gram538_run8 := by decide +kernel

private def box17503_7_gram538_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram538_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a2))).map Grid.toRows)
private def box17503_7_gram538_run16 : Option (Grid 11) := box17503_7_gram538_run16Rows.map Grid.ofRows
private theorem box17503_7_gram538_run16_eq : (box17503_7_gram538_run8.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a2)) = box17503_7_gram538_run16 := by decide +kernel

private def box17503_7_gram538_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram538_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1))).map Grid.toRows)
private def box17503_7_gram538_run24 : Option (Grid 11) := box17503_7_gram538_run24Rows.map Grid.ofRows
private theorem box17503_7_gram538_run24_eq : (box17503_7_gram538_run16.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1)) = box17503_7_gram538_run24 := by decide +kernel

private def box17503_7_gram538_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram538_run24.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a1))).map Grid.toRows)
private def box17503_7_gram538_run32 : Option (Grid 11) := box17503_7_gram538_run32Rows.map Grid.ofRows
private theorem box17503_7_gram538_run32_eq : (box17503_7_gram538_run24.bind (run row17503Orientation.signs 8 0x21766194718391a2872164802180729692768692607292a1)) = box17503_7_gram538_run32 := by decide +kernel

private def box17503_7_gram538_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram538_run32.bind (run row17503Orientation.signs 4 0x21766194718391a2))).map Grid.toRows)
private def box17503_7_gram538_run40 : Option (Grid 11) := box17503_7_gram538_run40Rows.map Grid.ofRows
private theorem box17503_7_gram538_run40_eq : (box17503_7_gram538_run32.bind (run row17503Orientation.signs 4 0x21766194718391a2)) = box17503_7_gram538_run40 := by decide +kernel

private theorem box17503_7_gram538_run : box17503_7_gram537_left.bind (run row17503Orientation.signs 44 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031) = box17503_7_gram538_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031 box17503_7_gram538_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5 box17503_7_gram538_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a2 box17503_7_gram538_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1 box17503_7_gram538_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x21766194718391a2872164802180729692768692607292a1 box17503_7_gram538_run32_eq (box17503_7_gram538_run40_eq)))))

def box17503_7_gram538 : Tree 11 := .close 44 0x21766194718391a2872164802180729692768692607292a172a172969276a28591a2976292a172a1a941823121806120321082a5a28591a282312180321082a5a2858231218082a5a28582313210218084a1a98140818031
private theorem box17503_7_gram538_checked : box17503_7_gram538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram537_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram538_run (by decide +kernel)

private def box17503_7_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram537_right.bind (run row17503Orientation.signs 4 0x438184a1a0818031))).map Grid.toRows)
private def box17503_7_gram539_run0 : Option (Grid 11) := box17503_7_gram539_run0Rows.map Grid.ofRows
private theorem box17503_7_gram539_run0_eq : (box17503_7_gram537_right.bind (run row17503Orientation.signs 4 0x438184a1a0818031)) = box17503_7_gram539_run0 := by decide +kernel

private theorem box17503_7_gram539_run : box17503_7_gram537_right.bind (run row17503Orientation.signs 4 0x438184a1a0818031) = box17503_7_gram539_run0 :=
  box17503_7_gram539_run0_eq

private def box17503_7_gram539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram539_run0 0 0 8 10 (-159642561373887) false).map Grid.toRows)
private def box17503_7_gram539_left : Option (Grid 11) := box17503_7_gram539_leftRows.map Grid.ofRows
private theorem box17503_7_gram539_left_eq : splitChild? row17503Orientation.signs box17503_7_gram539_run0 0 0 8 10 (-159642561373887) false = box17503_7_gram539_left := by decide +kernel

private def box17503_7_gram539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram539_run0 0 0 8 10 (-159642561373887) true).map Grid.toRows)
private def box17503_7_gram539_right : Option (Grid 11) := box17503_7_gram539_rightRows.map Grid.ofRows
private theorem box17503_7_gram539_right_eq : splitChild? row17503Orientation.signs box17503_7_gram539_run0 0 0 8 10 (-159642561373887) true = box17503_7_gram539_right := by decide +kernel

private def box17503_7_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram539_left.bind (run row17503Orientation.signs 8 0x403190a1a941903191a87483718387a1))).map Grid.toRows)
private def box17503_7_gram540_run0 : Option (Grid 11) := box17503_7_gram540_run0Rows.map Grid.ofRows
private theorem box17503_7_gram540_run0_eq : (box17503_7_gram539_left.bind (run row17503Orientation.signs 8 0x403190a1a941903191a87483718387a1)) = box17503_7_gram540_run0 := by decide +kernel

private theorem box17503_7_gram540_run : box17503_7_gram539_left.bind (run row17503Orientation.signs 8 0x403190a1a941903191a87483718387a1) = box17503_7_gram540_run0 :=
  box17503_7_gram540_run0_eq

private def box17503_7_gram540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram540_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram540_left : Option (Grid 11) := box17503_7_gram540_leftRows.map Grid.ofRows
private theorem box17503_7_gram540_left_eq : splitChild? row17503Orientation.signs box17503_7_gram540_run0 0 0 1 10 (108957103927980) false = box17503_7_gram540_left := by decide +kernel

private def box17503_7_gram540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram540_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram540_right : Option (Grid 11) := box17503_7_gram540_rightRows.map Grid.ofRows
private theorem box17503_7_gram540_right_eq : splitChild? row17503Orientation.signs box17503_7_gram540_run0 0 0 1 10 (108957103927980) true = box17503_7_gram540_right := by decide +kernel

private def box17503_7_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram540_left.bind (run row17503Orientation.signs 8 0x53a8a3856194a37153a864a7a385718397a187a153a871a474a154a1a371a941))).map Grid.toRows)
private def box17503_7_gram541_run0 : Option (Grid 11) := box17503_7_gram541_run0Rows.map Grid.ofRows
private theorem box17503_7_gram541_run0_eq : (box17503_7_gram540_left.bind (run row17503Orientation.signs 8 0x53a8a3856194a37153a864a7a385718397a187a153a871a474a154a1a371a941)) = box17503_7_gram541_run0 := by decide +kernel

private def box17503_7_gram541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram541_run0.bind (run row17503Orientation.signs 8 0x53a8a3856194a37153a864a7a3857183))).map Grid.toRows)
private def box17503_7_gram541_run8 : Option (Grid 11) := box17503_7_gram541_run8Rows.map Grid.ofRows
private theorem box17503_7_gram541_run8_eq : (box17503_7_gram541_run0.bind (run row17503Orientation.signs 8 0x53a8a3856194a37153a864a7a3857183)) = box17503_7_gram541_run8 := by decide +kernel

private theorem box17503_7_gram541_run : box17503_7_gram540_left.bind (run row17503Orientation.signs 16 0x53a8a3856194a37153a864a7a385718397a187a153a871a474a154a1a371a941) = box17503_7_gram541_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x53a8a3856194a37153a864a7a385718397a187a153a871a474a154a1a371a941 box17503_7_gram541_run0_eq (box17503_7_gram541_run8_eq)

private def box17503_7_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram541_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram541_left : Option (Grid 11) := box17503_7_gram541_leftRows.map Grid.ofRows
private theorem box17503_7_gram541_left_eq : splitChild? row17503Orientation.signs box17503_7_gram541_run8 0 0 1 8 (136258057965871) false = box17503_7_gram541_left := by decide +kernel

private def box17503_7_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram541_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram541_right : Option (Grid 11) := box17503_7_gram541_rightRows.map Grid.ofRows
private theorem box17503_7_gram541_right_eq : splitChild? row17503Orientation.signs box17503_7_gram541_run8 0 0 1 8 (136258057965871) true = box17503_7_gram541_right := by decide +kernel

private def box17503_7_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram541_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183518387a184a1a3819381a08190818031))).map Grid.toRows)
private def box17503_7_gram542_run0 : Option (Grid 11) := box17503_7_gram542_run0Rows.map Grid.ofRows
private theorem box17503_7_gram542_run0_eq : (box17503_7_gram541_left.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183518387a184a1a3819381a08190818031)) = box17503_7_gram542_run0 := by decide +kernel

private def box17503_7_gram542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram542_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183))).map Grid.toRows)
private def box17503_7_gram542_run8 : Option (Grid 11) := box17503_7_gram542_run8Rows.map Grid.ofRows
private theorem box17503_7_gram542_run8_eq : (box17503_7_gram542_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183)) = box17503_7_gram542_run8 := by decide +kernel

private def box17503_7_gram542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram542_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a1))).map Grid.toRows)
private def box17503_7_gram542_run16 : Option (Grid 11) := box17503_7_gram542_run16Rows.map Grid.ofRows
private theorem box17503_7_gram542_run16_eq : (box17503_7_gram542_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a1)) = box17503_7_gram542_run16 := by decide +kernel

private def box17503_7_gram542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram542_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231))).map Grid.toRows)
private def box17503_7_gram542_run24 : Option (Grid 11) := box17503_7_gram542_run24Rows.map Grid.ofRows
private theorem box17503_7_gram542_run24_eq : (box17503_7_gram542_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a285976292a1a271a25172518231)) = box17503_7_gram542_run24 := by decide +kernel

private def box17503_7_gram542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram542_run24.bind (run row17503Orientation.signs 3 0x21a721977296))).map Grid.toRows)
private def box17503_7_gram542_run32 : Option (Grid 11) := box17503_7_gram542_run32Rows.map Grid.ofRows
private theorem box17503_7_gram542_run32_eq : (box17503_7_gram542_run24.bind (run row17503Orientation.signs 3 0x21a721977296)) = box17503_7_gram542_run32 := by decide +kernel

private theorem box17503_7_gram542_run : box17503_7_gram541_left.bind (run row17503Orientation.signs 35 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183518387a184a1a3819381a08190818031) = box17503_7_gram542_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183518387a184a1a3819381a08190818031 box17503_7_gram542_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183 box17503_7_gram542_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a1 box17503_7_gram542_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x21a7219772969276a285976292a1a271a25172518231 box17503_7_gram542_run24_eq (box17503_7_gram542_run32_eq))))

def box17503_7_gram542 : Tree 11 := .close 35 0x21a7219772969276a285976292a1a271a25172518231a9802180321051987296954397a175a154a192a1438121a053a851a8a0987183518387a184a1a3819381a08190818031
private theorem box17503_7_gram542_checked : box17503_7_gram542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram541_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram542_run (by decide +kernel)

private def box17503_7_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram541_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183504387a197814381a081908140818031))).map Grid.toRows)
private def box17503_7_gram543_run0 : Option (Grid 11) := box17503_7_gram543_run0Rows.map Grid.ofRows
private theorem box17503_7_gram543_run0_eq : (box17503_7_gram541_right.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183504387a197814381a081908140818031)) = box17503_7_gram543_run0 := by decide +kernel

private def box17503_7_gram543_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram543_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183))).map Grid.toRows)
private def box17503_7_gram543_run8 : Option (Grid 11) := box17503_7_gram543_run8Rows.map Grid.ofRows
private theorem box17503_7_gram543_run8_eq : (box17503_7_gram543_run0.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183)) = box17503_7_gram543_run8 := by decide +kernel

private def box17503_7_gram543_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram543_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a67165717031))).map Grid.toRows)
private def box17503_7_gram543_run16 : Option (Grid 11) := box17503_7_gram543_run16Rows.map Grid.ofRows
private theorem box17503_7_gram543_run16_eq : (box17503_7_gram543_run8.bind (run row17503Orientation.signs 8 0x10a7a09670969076605297a1a67165717031)) = box17503_7_gram543_run16 := by decide +kernel

private def box17503_7_gram543_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram543_run16.bind (run row17503Orientation.signs 1 0x10a7))).map Grid.toRows)
private def box17503_7_gram543_run24 : Option (Grid 11) := box17503_7_gram543_run24Rows.map Grid.ofRows
private theorem box17503_7_gram543_run24_eq : (box17503_7_gram543_run16.bind (run row17503Orientation.signs 1 0x10a7)) = box17503_7_gram543_run24 := by decide +kernel

private theorem box17503_7_gram543_run : box17503_7_gram541_right.bind (run row17503Orientation.signs 25 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183504387a197814381a081908140818031) = box17503_7_gram543_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183504387a197814381a081908140818031 box17503_7_gram543_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183 box17503_7_gram543_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x10a7a09670969076605297a1a67165717031 box17503_7_gram543_run16_eq (box17503_7_gram543_run24_eq)))

def box17503_7_gram543 : Tree 11 := .close 25 0x10a7a09670969076605297a1a6716571703161a975a891a851a850a8a098a6977183504387a197814381a081908140818031
private theorem box17503_7_gram543_checked : box17503_7_gram543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram541_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram543_run (by decide +kernel)

def box17503_7_gram541 : Tree 11 := .split 16 0x53a8a3856194a37153a864a7a385718397a187a153a871a474a154a1a371a941 1 8 (136258057965871) box17503_7_gram542 box17503_7_gram543
private theorem box17503_7_gram541_checked : box17503_7_gram541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram540_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram541_run box17503_7_gram541_left_eq box17503_7_gram541_right_eq box17503_7_gram542_checked box17503_7_gram543_checked

private def box17503_7_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram540_right.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a851a864a791a4718387a184a174a1a371))).map Grid.toRows)
private def box17503_7_gram544_run0 : Option (Grid 11) := box17503_7_gram544_run0Rows.map Grid.ofRows
private theorem box17503_7_gram544_run0_eq : (box17503_7_gram540_right.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a851a864a791a4718387a184a174a1a371)) = box17503_7_gram544_run0 := by decide +kernel

private def box17503_7_gram544_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram544_run0.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a8))).map Grid.toRows)
private def box17503_7_gram544_run8 : Option (Grid 11) := box17503_7_gram544_run8Rows.map Grid.ofRows
private theorem box17503_7_gram544_run8_eq : (box17503_7_gram544_run0.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a8)) = box17503_7_gram544_run8 := by decide +kernel

private def box17503_7_gram544_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram544_run8.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a19381))).map Grid.toRows)
private def box17503_7_gram544_run16 : Option (Grid 11) := box17503_7_gram544_run16Rows.map Grid.ofRows
private theorem box17503_7_gram544_run16_eq : (box17503_7_gram544_run8.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a19381)) = box17503_7_gram544_run16 := by decide +kernel

private def box17503_7_gram544_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram544_run16.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098))).map Grid.toRows)
private def box17503_7_gram544_run24 : Option (Grid 11) := box17503_7_gram544_run24Rows.map Grid.ofRows
private theorem box17503_7_gram544_run24_eq : (box17503_7_gram544_run16.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098)) = box17503_7_gram544_run24 := by decide +kernel

private def box17503_7_gram544_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram544_run24.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a096))).map Grid.toRows)
private def box17503_7_gram544_run32 : Option (Grid 11) := box17503_7_gram544_run32Rows.map Grid.ofRows
private theorem box17503_7_gram544_run32_eq : (box17503_7_gram544_run24.bind (run row17503Orientation.signs 8 0x7261725121a06130a21063a961a960a9a096)) = box17503_7_gram544_run32 := by decide +kernel

private def box17503_7_gram544_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram544_run32.bind (run row17503Orientation.signs 1 0x7261))).map Grid.toRows)
private def box17503_7_gram544_run40 : Option (Grid 11) := box17503_7_gram544_run40Rows.map Grid.ofRows
private theorem box17503_7_gram544_run40_eq : (box17503_7_gram544_run32.bind (run row17503Orientation.signs 1 0x7261)) = box17503_7_gram544_run40 := by decide +kernel

private theorem box17503_7_gram544_run : box17503_7_gram540_right.bind (run row17503Orientation.signs 41 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a851a864a791a4718387a184a174a1a371) = box17503_7_gram544_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a851a864a791a4718387a184a174a1a371 box17503_7_gram544_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a8 box17503_7_gram544_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a19381 box17503_7_gram544_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098 box17503_7_gram544_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x7261725121a06130a21063a961a960a9a096 box17503_7_gram544_run32_eq (box17503_7_gram544_run40_eq)))))

def box17503_7_gram544 : Tree 11 := .close 41 0x7261725121a06130a21063a961a960a9a0969076605275a1a671657161a95198a098a6976194508495a354a397a154a1938143819081a371a941703175a853a891a851a864a791a4718387a184a174a1a371
private theorem box17503_7_gram544_checked : box17503_7_gram544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram540_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram544_run (by decide +kernel)

def box17503_7_gram540 : Tree 11 := .split 8 0x403190a1a941903191a87483718387a1 1 10 (108957103927980) box17503_7_gram541 box17503_7_gram544
private theorem box17503_7_gram540_checked : box17503_7_gram540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram539_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram540_run box17503_7_gram540_left_eq box17503_7_gram540_right_eq box17503_7_gram541_checked box17503_7_gram544_checked

private def box17503_7_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram539_right.bind (run row17503Orientation.signs 4 0xa2859083938191a8))).map Grid.toRows)
private def box17503_7_gram545_run0 : Option (Grid 11) := box17503_7_gram545_run0Rows.map Grid.ofRows
private theorem box17503_7_gram545_run0_eq : (box17503_7_gram539_right.bind (run row17503Orientation.signs 4 0xa2859083938191a8)) = box17503_7_gram545_run0 := by decide +kernel

private theorem box17503_7_gram545_run : box17503_7_gram539_right.bind (run row17503Orientation.signs 4 0xa2859083938191a8) = box17503_7_gram545_run0 :=
  box17503_7_gram545_run0_eq

private def box17503_7_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram545_run0 0 0 1 10 (108957103927980) false).map Grid.toRows)
private def box17503_7_gram545_left : Option (Grid 11) := box17503_7_gram545_leftRows.map Grid.ofRows
private theorem box17503_7_gram545_left_eq : splitChild? row17503Orientation.signs box17503_7_gram545_run0 0 0 1 10 (108957103927980) false = box17503_7_gram545_left := by decide +kernel

private def box17503_7_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram545_run0 0 0 1 10 (108957103927980) true).map Grid.toRows)
private def box17503_7_gram545_right : Option (Grid 11) := box17503_7_gram545_rightRows.map Grid.ofRows
private theorem box17503_7_gram545_right_eq : splitChild? row17503Orientation.signs box17503_7_gram545_run0 0 0 1 10 (108957103927980) true = box17503_7_gram545_right := by decide +kernel

private def box17503_7_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram545_left.bind (run row17503Orientation.signs 8 0xa38590a1a041403153a854a151a8748387a184a1a941))).map Grid.toRows)
private def box17503_7_gram546_run0 : Option (Grid 11) := box17503_7_gram546_run0Rows.map Grid.ofRows
private theorem box17503_7_gram546_run0_eq : (box17503_7_gram545_left.bind (run row17503Orientation.signs 8 0xa38590a1a041403153a854a151a8748387a184a1a941)) = box17503_7_gram546_run0 := by decide +kernel

private def box17503_7_gram546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram546_run0.bind (run row17503Orientation.signs 3 0xa38590a1a041))).map Grid.toRows)
private def box17503_7_gram546_run8 : Option (Grid 11) := box17503_7_gram546_run8Rows.map Grid.ofRows
private theorem box17503_7_gram546_run8_eq : (box17503_7_gram546_run0.bind (run row17503Orientation.signs 3 0xa38590a1a041)) = box17503_7_gram546_run8 := by decide +kernel

private theorem box17503_7_gram546_run : box17503_7_gram545_left.bind (run row17503Orientation.signs 11 0xa38590a1a041403153a854a151a8748387a184a1a941) = box17503_7_gram546_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa38590a1a041403153a854a151a8748387a184a1a941 box17503_7_gram546_run0_eq (box17503_7_gram546_run8_eq)

private def box17503_7_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram546_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram546_left : Option (Grid 11) := box17503_7_gram546_leftRows.map Grid.ofRows
private theorem box17503_7_gram546_left_eq : splitChild? row17503Orientation.signs box17503_7_gram546_run8 0 0 1 8 (136258057965871) false = box17503_7_gram546_left := by decide +kernel

private def box17503_7_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram546_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram546_right : Option (Grid 11) := box17503_7_gram546_rightRows.map Grid.ofRows
private theorem box17503_7_gram546_right_eq : splitChild? row17503Orientation.signs box17503_7_gram546_run8 0 0 1 8 (136258057965871) true = box17503_7_gram546_right := by decide +kernel

private def box17503_7_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram546_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a871835183a081a03153a8a38190818031))).map Grid.toRows)
private def box17503_7_gram547_run0 : Option (Grid 11) := box17503_7_gram547_run0Rows.map Grid.ofRows
private theorem box17503_7_gram547_run0_eq : (box17503_7_gram546_left.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a871835183a081a03153a8a38190818031)) = box17503_7_gram547_run0 := by decide +kernel

private def box17503_7_gram547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram547_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8))).map Grid.toRows)
private def box17503_7_gram547_run8 : Option (Grid 11) := box17503_7_gram547_run8Rows.map Grid.ofRows
private theorem box17503_7_gram547_run8_eq : (box17503_7_gram547_run0.bind (run row17503Orientation.signs 8 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8)) = box17503_7_gram547_run8 := by decide +kernel

private def box17503_7_gram547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram547_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28597a192a1))).map Grid.toRows)
private def box17503_7_gram547_run16 : Option (Grid 11) := box17503_7_gram547_run16Rows.map Grid.ofRows
private theorem box17503_7_gram547_run16_eq : (box17503_7_gram547_run8.bind (run row17503Orientation.signs 6 0x21a772969276a28597a192a1)) = box17503_7_gram547_run16 := by decide +kernel

private theorem box17503_7_gram547_run : box17503_7_gram546_left.bind (run row17503Orientation.signs 22 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a871835183a081a03153a8a38190818031) = box17503_7_gram547_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a871835183a081a03153a8a38190818031 box17503_7_gram547_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a8 box17503_7_gram547_run8_eq (box17503_7_gram547_run16_eq))

def box17503_7_gram547 : Tree 11 := .close 22 0x21a772969276a28597a192a172a1a25182a0a9802180215051a850a871835183a081a03153a8a38190818031
private theorem box17503_7_gram547_checked : box17503_7_gram547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram546_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram547_run (by decide +kernel)

private def box17503_7_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram546_right.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a47183504387a184a174a17481a3814381a0818031))).map Grid.toRows)
private def box17503_7_gram548_run0 : Option (Grid 11) := box17503_7_gram548_run0Rows.map Grid.ofRows
private theorem box17503_7_gram548_run0_eq : (box17503_7_gram546_right.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a47183504387a184a174a17481a3814381a0818031)) = box17503_7_gram548_run0 := by decide +kernel

private def box17503_7_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run0.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a471835043))).map Grid.toRows)
private def box17503_7_gram548_run8 : Option (Grid 11) := box17503_7_gram548_run8Rows.map Grid.ofRows
private theorem box17503_7_gram548_run8_eq : (box17503_7_gram548_run0.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a471835043)) = box17503_7_gram548_run8 := by decide +kernel

private def box17503_7_gram548_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run8.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381))).map Grid.toRows)
private def box17503_7_gram548_run16 : Option (Grid 11) := box17503_7_gram548_run16Rows.map Grid.ofRows
private theorem box17503_7_gram548_run16_eq : (box17503_7_gram548_run8.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381)) = box17503_7_gram548_run16 := by decide +kernel

private def box17503_7_gram548_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run16.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a85198))).map Grid.toRows)
private def box17503_7_gram548_run24 : Option (Grid 11) := box17503_7_gram548_run24Rows.map Grid.ofRows
private theorem box17503_7_gram548_run24_eq : (box17503_7_gram548_run16.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a85198)) = box17503_7_gram548_run24 := by decide +kernel

private def box17503_7_gram548_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run24.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543))).map Grid.toRows)
private def box17503_7_gram548_run32 : Option (Grid 11) := box17503_7_gram548_run32Rows.map Grid.ofRows
private theorem box17503_7_gram548_run32_eq : (box17503_7_gram548_run24.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543)) = box17503_7_gram548_run32 := by decide +kernel

private def box17503_7_gram548_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run32.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a1))).map Grid.toRows)
private def box17503_7_gram548_run40 : Option (Grid 11) := box17503_7_gram548_run40Rows.map Grid.ofRows
private theorem box17503_7_gram548_run40_eq : (box17503_7_gram548_run32.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194605265717251648061206194605275a1)) = box17503_7_gram548_run40 := by decide +kernel

private def box17503_7_gram548_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run40.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194))).map Grid.toRows)
private def box17503_7_gram548_run48 : Option (Grid 11) := box17503_7_gram548_run48Rows.map Grid.ofRows
private theorem box17503_7_gram548_run48_eq : (box17503_7_gram548_run40.bind (run row17503Orientation.signs 8 0x618086408630613063206310321021766194)) = box17503_7_gram548_run48 := by decide +kernel

private def box17503_7_gram548_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram548_run48.bind (run row17503Orientation.signs 1 0x6180))).map Grid.toRows)
private def box17503_7_gram548_run56 : Option (Grid 11) := box17503_7_gram548_run56Rows.map Grid.ofRows
private theorem box17503_7_gram548_run56_eq : (box17503_7_gram548_run48.bind (run row17503Orientation.signs 1 0x6180)) = box17503_7_gram548_run56 := by decide +kernel

private theorem box17503_7_gram548_run : box17503_7_gram546_right.bind (run row17503Orientation.signs 57 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a47183504387a184a174a17481a3814381a0818031) = box17503_7_gram548_run56 :=
  run_from_eq row17503Orientation.signs 8 49 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a47183504387a184a174a17481a3814381a0818031 box17503_7_gram548_run0_eq (run_from_eq row17503Orientation.signs 8 41 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a471835043 box17503_7_gram548_run8_eq (run_from_eq row17503Orientation.signs 8 33 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381 box17503_7_gram548_run16_eq (run_from_eq row17503Orientation.signs 8 25 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a85198 box17503_7_gram548_run24_eq (run_from_eq row17503Orientation.signs 8 17 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543 box17503_7_gram548_run32_eq (run_from_eq row17503Orientation.signs 8 9 0x618086408630613063206310321021766194605265717251648061206194605275a1 box17503_7_gram548_run40_eq (run_from_eq row17503Orientation.signs 8 1 0x618086408630613063206310321021766194 box17503_7_gram548_run48_eq (box17503_7_gram548_run56_eq)))))))

def box17503_7_gram548 : Tree 11 := .close 57 0x618086408630613063206310321021766194605265717251648061206194605275a16571612051a850a8519864a761949543605275a174a154a1a041403150a8519864a77183954387a174a154a193814381a041403153a891a851a871a47183504387a184a174a17481a3814381a0818031
private theorem box17503_7_gram548_checked : box17503_7_gram548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram546_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram548_run (by decide +kernel)

def box17503_7_gram546 : Tree 11 := .split 11 0xa38590a1a041403153a854a151a8748387a184a1a941 1 8 (136258057965871) box17503_7_gram547 box17503_7_gram548
private theorem box17503_7_gram546_checked : box17503_7_gram546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram545_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram546_run box17503_7_gram546_left_eq box17503_7_gram546_right_eq box17503_7_gram547_checked box17503_7_gram548_checked

private def box17503_7_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram545_right.bind (run row17503Orientation.signs 8 0x53a854a192a1a371a941903191a851a891a451a4748387a1))).map Grid.toRows)
private def box17503_7_gram549_run0 : Option (Grid 11) := box17503_7_gram549_run0Rows.map Grid.ofRows
private theorem box17503_7_gram549_run0_eq : (box17503_7_gram545_right.bind (run row17503Orientation.signs 8 0x53a854a192a1a371a941903191a851a891a451a4748387a1)) = box17503_7_gram549_run0 := by decide +kernel

private def box17503_7_gram549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram549_run0.bind (run row17503Orientation.signs 4 0x53a854a192a1a371))).map Grid.toRows)
private def box17503_7_gram549_run8 : Option (Grid 11) := box17503_7_gram549_run8Rows.map Grid.ofRows
private theorem box17503_7_gram549_run8_eq : (box17503_7_gram549_run0.bind (run row17503Orientation.signs 4 0x53a854a192a1a371)) = box17503_7_gram549_run8 := by decide +kernel

private theorem box17503_7_gram549_run : box17503_7_gram545_right.bind (run row17503Orientation.signs 12 0x53a854a192a1a371a941903191a851a891a451a4748387a1) = box17503_7_gram549_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x53a854a192a1a371a941903191a851a891a451a4748387a1 box17503_7_gram549_run0_eq (box17503_7_gram549_run8_eq)

private def box17503_7_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram549_run8 0 0 1 8 (136258057965871) false).map Grid.toRows)
private def box17503_7_gram549_left : Option (Grid 11) := box17503_7_gram549_leftRows.map Grid.ofRows
private theorem box17503_7_gram549_left_eq : splitChild? row17503Orientation.signs box17503_7_gram549_run8 0 0 1 8 (136258057965871) false = box17503_7_gram549_left := by decide +kernel

private def box17503_7_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram549_run8 0 0 1 8 (136258057965871) true).map Grid.toRows)
private def box17503_7_gram549_right : Option (Grid 11) := box17503_7_gram549_rightRows.map Grid.ofRows
private theorem box17503_7_gram549_right_eq : splitChild? row17503Orientation.signs box17503_7_gram549_run8 0 0 1 8 (136258057965871) true = box17503_7_gram549_right := by decide +kernel

private def box17503_7_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram549_left.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a8519871839543504387a184a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_7_gram550_run0 : Option (Grid 11) := box17503_7_gram550_run0Rows.map Grid.ofRows
private theorem box17503_7_gram550_run0_eq : (box17503_7_gram549_left.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a8519871839543504387a184a1a38193814381a08140818031)) = box17503_7_gram550_run0 := by decide +kernel

private def box17503_7_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram550_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a85198718395435043))).map Grid.toRows)
private def box17503_7_gram550_run8 : Option (Grid 11) := box17503_7_gram550_run8Rows.map Grid.ofRows
private theorem box17503_7_gram550_run8_eq : (box17503_7_gram550_run0.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a85198718395435043)) = box17503_7_gram550_run8 := by decide +kernel

private def box17503_7_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram550_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a19781))).map Grid.toRows)
private def box17503_7_gram550_run16 : Option (Grid 11) := box17503_7_gram550_run16Rows.map Grid.ofRows
private theorem box17503_7_gram550_run16_eq : (box17503_7_gram550_run8.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a19781)) = box17503_7_gram550_run16 := by decide +kernel

private def box17503_7_gram550_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram550_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a8))).map Grid.toRows)
private def box17503_7_gram550_run24 : Option (Grid 11) := box17503_7_gram550_run24Rows.map Grid.ofRows
private theorem box17503_7_gram550_run24_eq : (box17503_7_gram550_run16.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a8)) = box17503_7_gram550_run24 := by decide +kernel

private def box17503_7_gram550_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram550_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a94296927690766052657172514251))).map Grid.toRows)
private def box17503_7_gram550_run32 : Option (Grid 11) := box17503_7_gram550_run32Rows.map Grid.ofRows
private theorem box17503_7_gram550_run32_eq : (box17503_7_gram550_run24.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a210321021a94296927690766052657172514251)) = box17503_7_gram550_run32 := by decide +kernel

private def box17503_7_gram550_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram550_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210))).map Grid.toRows)
private def box17503_7_gram550_run40 : Option (Grid 11) := box17503_7_gram550_run40Rows.map Grid.ofRows
private theorem box17503_7_gram550_run40_eq : (box17503_7_gram550_run32.bind (run row17503Orientation.signs 8 0xa941a9219180218082402130a2103210)) = box17503_7_gram550_run40 := by decide +kernel

private theorem box17503_7_gram550_run : box17503_7_gram549_left.bind (run row17503Orientation.signs 48 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a8519871839543504387a184a1a38193814381a08140818031) = box17503_7_gram550_run40 :=
  run_from_eq row17503Orientation.signs 8 40 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a8519871839543504387a184a1a38193814381a08140818031 box17503_7_gram550_run0_eq (run_from_eq row17503Orientation.signs 8 32 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a85198718395435043 box17503_7_gram550_run8_eq (run_from_eq row17503Orientation.signs 8 24 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a19781 box17503_7_gram550_run16_eq (run_from_eq row17503Orientation.signs 8 16 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a8 box17503_7_gram550_run24_eq (run_from_eq row17503Orientation.signs 8 8 0xa941a9219180218082402130a210321021a94296927690766052657172514251 box17503_7_gram550_run32_eq (box17503_7_gram550_run40_eq)))))

def box17503_7_gram550 : Tree 11 := .close 48 0xa941a9219180218082402130a210321021a942969276907660526571725142516120519861949543605275a154a151a850a8519864a7954397a174a154a197814381a041703153a8519871839543504387a184a1a38193814381a08140818031
private theorem box17503_7_gram550_checked : box17503_7_gram550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram549_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram550_run (by decide +kernel)

private def box17503_7_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram549_right.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3718387a1a981a3819381a08190818031))).map Grid.toRows)
private def box17503_7_gram551_run0 : Option (Grid 11) := box17503_7_gram551_run0Rows.map Grid.ofRows
private theorem box17503_7_gram551_run0_eq : (box17503_7_gram549_right.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3718387a1a981a3819381a08190818031)) = box17503_7_gram551_run0 := by decide +kernel

private def box17503_7_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram551_run0.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3))).map Grid.toRows)
private def box17503_7_gram551_run8 : Option (Grid 11) := box17503_7_gram551_run8Rows.map Grid.ofRows
private theorem box17503_7_gram551_run8_eq : (box17503_7_gram551_run0.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3)) = box17503_7_gram551_run8 := by decide +kernel

private def box17503_7_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram551_run8.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251))).map Grid.toRows)
private def box17503_7_gram551_run16 : Option (Grid 11) := box17503_7_gram551_run16Rows.map Grid.ofRows
private theorem box17503_7_gram551_run16_eq : (box17503_7_gram551_run8.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251)) = box17503_7_gram551_run16 := by decide +kernel

private def box17503_7_gram551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram551_run16.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296))).map Grid.toRows)
private def box17503_7_gram551_run24 : Option (Grid 11) := box17503_7_gram551_run24Rows.map Grid.ofRows
private theorem box17503_7_gram551_run24_eq : (box17503_7_gram551_run16.bind (run row17503Orientation.signs 8 0x976292a1a271a25172512180213032a951987296)) = box17503_7_gram551_run24 := by decide +kernel

private def box17503_7_gram551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram551_run24.bind (run row17503Orientation.signs 2 0x976292a1))).map Grid.toRows)
private def box17503_7_gram551_run32 : Option (Grid 11) := box17503_7_gram551_run32Rows.map Grid.ofRows
private theorem box17503_7_gram551_run32_eq : (box17503_7_gram551_run24.bind (run row17503Orientation.signs 2 0x976292a1)) = box17503_7_gram551_run32 := by decide +kernel

private theorem box17503_7_gram551_run : box17503_7_gram549_right.bind (run row17503Orientation.signs 34 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3718387a1a981a3819381a08190818031) = box17503_7_gram551_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3718387a1a981a3819381a08190818031 box17503_7_gram551_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3 box17503_7_gram551_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251 box17503_7_gram551_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x976292a1a271a25172512180213032a951987296 box17503_7_gram551_run24_eq (box17503_7_gram551_run32_eq))))

def box17503_7_gram551 : Tree 11 := .close 34 0x976292a1a271a25172512180213032a951987296927697a195a175a192a19381a3717251a94121a075a891a851a85198a09895a3718387a1a981a3819381a08190818031
private theorem box17503_7_gram551_checked : box17503_7_gram551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram549_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram551_run (by decide +kernel)

def box17503_7_gram549 : Tree 11 := .split 12 0x53a854a192a1a371a941903191a851a891a451a4748387a1 1 8 (136258057965871) box17503_7_gram550 box17503_7_gram551
private theorem box17503_7_gram549_checked : box17503_7_gram549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram545_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram549_run box17503_7_gram549_left_eq box17503_7_gram549_right_eq box17503_7_gram550_checked box17503_7_gram551_checked

def box17503_7_gram545 : Tree 11 := .split 4 0xa2859083938191a8 1 10 (108957103927980) box17503_7_gram546 box17503_7_gram549
private theorem box17503_7_gram545_checked : box17503_7_gram545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram539_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram545_run box17503_7_gram545_left_eq box17503_7_gram545_right_eq box17503_7_gram546_checked box17503_7_gram549_checked

def box17503_7_gram539 : Tree 11 := .split 4 0x438184a1a0818031 8 10 (-159642561373887) box17503_7_gram540 box17503_7_gram545
private theorem box17503_7_gram539_checked : box17503_7_gram539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram537_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram539_run box17503_7_gram539_left_eq box17503_7_gram539_right_eq box17503_7_gram540_checked box17503_7_gram545_checked

def box17503_7_gram537 : Tree 11 := .split 0 0x0 1 8 (123978338667382) box17503_7_gram538 box17503_7_gram539
private theorem box17503_7_gram537_checked : box17503_7_gram537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram533_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram537_run box17503_7_gram537_left_eq box17503_7_gram537_right_eq box17503_7_gram538_checked box17503_7_gram539_checked

def box17503_7_gram533 : Tree 11 := .split 0 0x0 8 10 (-172313925735363) box17503_7_gram534 box17503_7_gram537
private theorem box17503_7_gram533_checked : box17503_7_gram533.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram532_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram533_run box17503_7_gram533_left_eq box17503_7_gram533_right_eq box17503_7_gram534_checked box17503_7_gram537_checked

private def box17503_7_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371))).map Grid.toRows)
private def box17503_7_gram552_run0 : Option (Grid 11) := box17503_7_gram552_run0Rows.map Grid.ofRows
private theorem box17503_7_gram552_run0_eq : (box17503_7_gram532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371)) = box17503_7_gram552_run0 := by decide +kernel

private theorem box17503_7_gram552_run : box17503_7_gram532_right.bind (run row17503Orientation.signs 3 0x91a451a4a371) = box17503_7_gram552_run0 :=
  box17503_7_gram552_run0_eq

private def box17503_7_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram552_run0 0 0 8 10 (-172313925735363) false).map Grid.toRows)
private def box17503_7_gram552_left : Option (Grid 11) := box17503_7_gram552_leftRows.map Grid.ofRows
private theorem box17503_7_gram552_left_eq : splitChild? row17503Orientation.signs box17503_7_gram552_run0 0 0 8 10 (-172313925735363) false = box17503_7_gram552_left := by decide +kernel

private def box17503_7_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram552_run0 0 0 8 10 (-172313925735363) true).map Grid.toRows)
private def box17503_7_gram552_right : Option (Grid 11) := box17503_7_gram552_rightRows.map Grid.ofRows
private theorem box17503_7_gram552_right_eq : splitChild? row17503Orientation.signs box17503_7_gram552_run0 0 0 8 10 (-172313925735363) true = box17503_7_gram552_right := by decide +kernel

private def box17503_7_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram552_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371a94164a953a891a8a385718387a1a981))).map Grid.toRows)
private def box17503_7_gram553_run0 : Option (Grid 11) := box17503_7_gram553_run0Rows.map Grid.ofRows
private theorem box17503_7_gram553_run0_eq : (box17503_7_gram552_left.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371a94164a953a891a8a385718387a1a981)) = box17503_7_gram553_run0 := by decide +kernel

private def box17503_7_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371))).map Grid.toRows)
private def box17503_7_gram553_run8 : Option (Grid 11) := box17503_7_gram553_run8Rows.map Grid.ofRows
private theorem box17503_7_gram553_run8_eq : (box17503_7_gram553_run0.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371)) = box17503_7_gram553_run8 := by decide +kernel

private def box17503_7_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a9))).map Grid.toRows)
private def box17503_7_gram553_run16 : Option (Grid 11) := box17503_7_gram553_run16Rows.map Grid.ofRows
private theorem box17503_7_gram553_run16_eq : (box17503_7_gram553_run8.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a9)) = box17503_7_gram553_run16 := by decide +kernel

private def box17503_7_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081))).map Grid.toRows)
private def box17503_7_gram553_run24 : Option (Grid 11) := box17503_7_gram553_run24Rows.map Grid.ofRows
private theorem box17503_7_gram553_run24_eq : (box17503_7_gram553_run16.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081)) = box17503_7_gram553_run24 := by decide +kernel

private def box17503_7_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a186716571637151986194))).map Grid.toRows)
private def box17503_7_gram553_run32 : Option (Grid 11) := box17503_7_gram553_run32Rows.map Grid.ofRows
private theorem box17503_7_gram553_run32_eq : (box17503_7_gram553_run24.bind (run row17503Orientation.signs 8 0x605265a16081a6718690618061306310509860849062605292a186716571637151986194)) = box17503_7_gram553_run32 := by decide +kernel

private def box17503_7_gram553_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run32.bind (run row17503Orientation.signs 8 0x605265a16081a671869061806130631050986084))).map Grid.toRows)
private def box17503_7_gram553_run40 : Option (Grid 11) := box17503_7_gram553_run40Rows.map Grid.ofRows
private theorem box17503_7_gram553_run40_eq : (box17503_7_gram553_run32.bind (run row17503Orientation.signs 8 0x605265a16081a671869061806130631050986084)) = box17503_7_gram553_run40 := by decide +kernel

private def box17503_7_gram553_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram553_run40.bind (run row17503Orientation.signs 2 0x605265a1))).map Grid.toRows)
private def box17503_7_gram553_run48 : Option (Grid 11) := box17503_7_gram553_run48Rows.map Grid.ofRows
private theorem box17503_7_gram553_run48_eq : (box17503_7_gram553_run40.bind (run row17503Orientation.signs 2 0x605265a1)) = box17503_7_gram553_run48 := by decide +kernel

private theorem box17503_7_gram553_run : box17503_7_gram552_left.bind (run row17503Orientation.signs 50 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371a94164a953a891a8a385718387a1a981) = box17503_7_gram553_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371a94164a953a891a8a385718387a1a981 box17503_7_gram553_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371 box17503_7_gram553_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a9 box17503_7_gram553_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081 box17503_7_gram553_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x605265a16081a6718690618061306310509860849062605292a186716571637151986194 box17503_7_gram553_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x605265a16081a671869061806130631050986084 box17503_7_gram553_run40_eq (box17503_7_gram553_run48_eq))))))

def box17503_7_gram553 : Tree 11 := .close 50 0x605265a16081a6718690618061306310509860849062605292a1867165716371519861946084508495a354a354a1938143819081408186719031803184a964a981a961a975a853a85198a385619495a39381a371a94164a953a891a8a385718387a1a981
private theorem box17503_7_gram553_checked : box17503_7_gram553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram552_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram553_run (by decide +kernel)

private def box17503_7_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram552_right.bind (run row17503Orientation.signs 7 0x903182a5a385a285938153a891a8))).map Grid.toRows)
private def box17503_7_gram554_run0 : Option (Grid 11) := box17503_7_gram554_run0Rows.map Grid.ofRows
private theorem box17503_7_gram554_run0_eq : (box17503_7_gram552_right.bind (run row17503Orientation.signs 7 0x903182a5a385a285938153a891a8)) = box17503_7_gram554_run0 := by decide +kernel

private theorem box17503_7_gram554_run : box17503_7_gram552_right.bind (run row17503Orientation.signs 7 0x903182a5a385a285938153a891a8) = box17503_7_gram554_run0 :=
  box17503_7_gram554_run0_eq

private def box17503_7_gram554_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram554_run0 0 0 1 8 (123978338667382) false).map Grid.toRows)
private def box17503_7_gram554_left : Option (Grid 11) := box17503_7_gram554_leftRows.map Grid.ofRows
private theorem box17503_7_gram554_left_eq : splitChild? row17503Orientation.signs box17503_7_gram554_run0 0 0 1 8 (123978338667382) false = box17503_7_gram554_left := by decide +kernel

private def box17503_7_gram554_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_7_gram554_run0 0 0 1 8 (123978338667382) true).map Grid.toRows)
private def box17503_7_gram554_right : Option (Grid 11) := box17503_7_gram554_rightRows.map Grid.ofRows
private theorem box17503_7_gram554_right_eq : splitChild? row17503Orientation.signs box17503_7_gram554_run0 0 0 1 8 (123978338667382) true = box17503_7_gram554_right := by decide +kernel

private def box17503_7_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram554_left.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a28582313210a9802180a098a08190818031))).map Grid.toRows)
private def box17503_7_gram555_run0 : Option (Grid 11) := box17503_7_gram555_run0Rows.map Grid.ofRows
private theorem box17503_7_gram555_run0_eq : (box17503_7_gram554_left.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a28582313210a9802180a098a08190818031)) = box17503_7_gram555_run0 := by decide +kernel

private def box17503_7_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram555_run0.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a285))).map Grid.toRows)
private def box17503_7_gram555_run8 : Option (Grid 11) := box17503_7_gram555_run8Rows.map Grid.ofRows
private theorem box17503_7_gram555_run8_eq : (box17503_7_gram555_run0.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a285)) = box17503_7_gram555_run8 := by decide +kernel

private def box17503_7_gram555_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram555_run8.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a941823121803210))).map Grid.toRows)
private def box17503_7_gram555_run16 : Option (Grid 11) := box17503_7_gram555_run16Rows.map Grid.ofRows
private theorem box17503_7_gram555_run16_eq : (box17503_7_gram555_run8.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a9729682a5a285619491a2a941823121803210)) = box17503_7_gram555_run16 := by decide +kernel

private def box17503_7_gram555_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram555_run16.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a97296))).map Grid.toRows)
private def box17503_7_gram555_run24 : Option (Grid 11) := box17503_7_gram555_run24Rows.map Grid.ofRows
private theorem box17503_7_gram555_run24_eq : (box17503_7_gram555_run16.bind (run row17503Orientation.signs 8 0x817387a271a2726187212180612021a97296)) = box17503_7_gram555_run24 := by decide +kernel

private def box17503_7_gram555_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram555_run24.bind (run row17503Orientation.signs 1 0x8173))).map Grid.toRows)
private def box17503_7_gram555_run32 : Option (Grid 11) := box17503_7_gram555_run32Rows.map Grid.ofRows
private theorem box17503_7_gram555_run32_eq : (box17503_7_gram555_run24.bind (run row17503Orientation.signs 1 0x8173)) = box17503_7_gram555_run32 := by decide +kernel

private theorem box17503_7_gram555_run : box17503_7_gram554_left.bind (run row17503Orientation.signs 33 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a28582313210a9802180a098a08190818031) = box17503_7_gram555_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a28582313210a9802180a098a08190818031 box17503_7_gram555_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a285 box17503_7_gram555_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x817387a271a2726187212180612021a9729682a5a285619491a2a941823121803210 box17503_7_gram555_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x817387a271a2726187212180612021a97296 box17503_7_gram555_run24_eq (box17503_7_gram555_run32_eq))))

def box17503_7_gram555 : Tree 11 := .close 33 0x817387a271a2726187212180612021a9729682a5a285619491a2a94182312180321064a991a2a69292a18231218082a5a28582313210a9802180a098a08190818031
private theorem box17503_7_gram555_checked : box17503_7_gram555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram554_left = true :=
  Tree.checkToFrom_close_eq box17503_7_gram555_run (by decide +kernel)

private def box17503_7_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram554_right.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183518387a184a192a1a981a381a0818031))).map Grid.toRows)
private def box17503_7_gram556_run0 : Option (Grid 11) := box17503_7_gram556_run0Rows.map Grid.ofRows
private theorem box17503_7_gram556_run0_eq : (box17503_7_gram554_right.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183518387a184a192a1a981a381a0818031)) = box17503_7_gram556_run0 := by decide +kernel

private def box17503_7_gram556_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run0.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183))).map Grid.toRows)
private def box17503_7_gram556_run8 : Option (Grid 11) := box17503_7_gram556_run8Rows.map Grid.ofRows
private theorem box17503_7_gram556_run8_eq : (box17503_7_gram556_run0.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183)) = box17503_7_gram556_run8 := by decide +kernel

private def box17503_7_gram556_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run8.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a19381))).map Grid.toRows)
private def box17503_7_gram556_run16 : Option (Grid 11) := box17503_7_gram556_run16Rows.map Grid.ofRows
private theorem box17503_7_gram556_run16_eq : (box17503_7_gram556_run8.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a19381)) = box17503_7_gram556_run16 := by decide +kernel

private def box17503_7_gram556_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run16.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a9))).map Grid.toRows)
private def box17503_7_gram556_run24 : Option (Grid 11) := box17503_7_gram556_run24Rows.map Grid.ofRows
private theorem box17503_7_gram556_run24_eq : (box17503_7_gram556_run16.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a9)) = box17503_7_gram556_run24 := by decide +kernel

private def box17503_7_gram556_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run24.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198))).map Grid.toRows)
private def box17503_7_gram556_run32 : Option (Grid 11) := box17503_7_gram556_run32Rows.map Grid.ofRows
private theorem box17503_7_gram556_run32_eq : (box17503_7_gram556_run24.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198)) = box17503_7_gram556_run32 := by decide +kernel

private def box17503_7_gram556_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run32.bind (run row17503Orientation.signs 8 0x10a440535062608165718690619460849062615260528671657164806120619460846052867165716480612061946052867165716480619460526571))).map Grid.toRows)
private def box17503_7_gram556_run40 : Option (Grid 11) := box17503_7_gram556_run40Rows.map Grid.ofRows
private theorem box17503_7_gram556_run40_eq : (box17503_7_gram556_run32.bind (run row17503Orientation.signs 8 0x10a440535062608165718690619460849062615260528671657164806120619460846052867165716480612061946052867165716480619460526571)) = box17503_7_gram556_run40 := by decide +kernel

private def box17503_7_gram556_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run40.bind (run row17503Orientation.signs 8 0x10a4405350626081657186906194608490626152605286716571648061206194608460528671657164806120))).map Grid.toRows)
private def box17503_7_gram556_run48 : Option (Grid 11) := box17503_7_gram556_run48Rows.map Grid.ofRows
private theorem box17503_7_gram556_run48_eq : (box17503_7_gram556_run40.bind (run row17503Orientation.signs 8 0x10a4405350626081657186906194608490626152605286716571648061206194608460528671657164806120)) = box17503_7_gram556_run48 := by decide +kernel

private def box17503_7_gram556_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run48.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480))).map Grid.toRows)
private def box17503_7_gram556_run56 : Option (Grid 11) := box17503_7_gram556_run56Rows.map Grid.ofRows
private theorem box17503_7_gram556_run56_eq : (box17503_7_gram556_run48.bind (run row17503Orientation.signs 8 0x10a44053506260816571869061946084906261526052867165716480)) = box17503_7_gram556_run56 := by decide +kernel

private def box17503_7_gram556_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_7_gram556_run56.bind (run row17503Orientation.signs 6 0x10a440535062608165718690))).map Grid.toRows)
private def box17503_7_gram556_run64 : Option (Grid 11) := box17503_7_gram556_run64Rows.map Grid.ofRows
private theorem box17503_7_gram556_run64_eq : (box17503_7_gram556_run56.bind (run row17503Orientation.signs 6 0x10a440535062608165718690)) = box17503_7_gram556_run64 := by decide +kernel

private theorem box17503_7_gram556_run : box17503_7_gram554_right.bind (run row17503Orientation.signs 70 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183518387a184a192a1a981a381a0818031) = box17503_7_gram556_run64 :=
  run_from_eq row17503Orientation.signs 8 62 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183518387a184a192a1a981a381a0818031 box17503_7_gram556_run0_eq (run_from_eq row17503Orientation.signs 8 54 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183 box17503_7_gram556_run8_eq (run_from_eq row17503Orientation.signs 8 46 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a19381 box17503_7_gram556_run16_eq (run_from_eq row17503Orientation.signs 8 38 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a9 box17503_7_gram556_run24_eq (run_from_eq row17503Orientation.signs 8 30 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198 box17503_7_gram556_run32_eq (run_from_eq row17503Orientation.signs 8 22 0x10a440535062608165718690619460849062615260528671657164806120619460846052867165716480612061946052867165716480619460526571 box17503_7_gram556_run40_eq (run_from_eq row17503Orientation.signs 8 14 0x10a4405350626081657186906194608490626152605286716571648061206194608460528671657164806120 box17503_7_gram556_run48_eq (run_from_eq row17503Orientation.signs 8 6 0x10a44053506260816571869061946084906261526052867165716480 box17503_7_gram556_run56_eq (box17503_7_gram556_run64_eq))))))))

def box17503_7_gram556 : Tree 11 := .close 70 0x10a44053506260816571869061946084906261526052867165716480612061946084605286716571648061206194605286716571648061946052657164805043605275a18671657153a85198a385619495a354a3504375a1403164a961a953a85198a09895a354a354a1938143819081a371a94175a853a891a87183518387a184a192a1a981a381a0818031
private theorem box17503_7_gram556_checked : box17503_7_gram556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram554_right = true :=
  Tree.checkToFrom_close_eq box17503_7_gram556_run (by decide +kernel)

def box17503_7_gram554 : Tree 11 := .split 7 0x903182a5a385a285938153a891a8 1 8 (123978338667382) box17503_7_gram555 box17503_7_gram556
private theorem box17503_7_gram554_checked : box17503_7_gram554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram552_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram554_run box17503_7_gram554_left_eq box17503_7_gram554_right_eq box17503_7_gram555_checked box17503_7_gram556_checked

def box17503_7_gram552 : Tree 11 := .split 3 0x91a451a4a371 8 10 (-172313925735363) box17503_7_gram553 box17503_7_gram554
private theorem box17503_7_gram552_checked : box17503_7_gram552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram532_right = true :=
  Tree.checkToFrom_split_eq box17503_7_gram552_run box17503_7_gram552_left_eq box17503_7_gram552_right_eq box17503_7_gram553_checked box17503_7_gram554_checked

def box17503_7_gram532 : Tree 11 := .split 0 0x0 1 10 (121628468289456) box17503_7_gram533 box17503_7_gram552
theorem box17503_7_gram532_checked : box17503_7_gram532.checkToFrom row17503Orientation.signs (fun _ => false) box17503_7_gram531_left = true :=
  Tree.checkToFrom_split_eq box17503_7_gram532_run box17503_7_gram532_left_eq box17503_7_gram532_right_eq box17503_7_gram533_checked box17503_7_gram552_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
