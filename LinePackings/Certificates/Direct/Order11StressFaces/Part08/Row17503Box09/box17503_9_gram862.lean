module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_9_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram776_right.bind (run row17503Orientation.signs 2 0x91a451a4))).map Grid.toRows)
private def box17503_9_gram862_run0 : Option (Grid 11) := box17503_9_gram862_run0Rows.map Grid.ofRows
private theorem box17503_9_gram862_run0_eq : (box17503_9_gram776_right.bind (run row17503Orientation.signs 2 0x91a451a4)) = box17503_9_gram862_run0 := by decide +kernel

private theorem box17503_9_gram862_run : box17503_9_gram776_right.bind (run row17503Orientation.signs 2 0x91a451a4) = box17503_9_gram862_run0 :=
  box17503_9_gram862_run0_eq

private def box17503_9_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram862_run0 0 0 8 10 (-123071375937893) false).map Grid.toRows)
private def box17503_9_gram862_left : Option (Grid 11) := box17503_9_gram862_leftRows.map Grid.ofRows
private theorem box17503_9_gram862_left_eq : splitChild? row17503Orientation.signs box17503_9_gram862_run0 0 0 8 10 (-123071375937893) false = box17503_9_gram862_left := by decide +kernel

private def box17503_9_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram862_run0 0 0 8 10 (-123071375937893) true).map Grid.toRows)
private def box17503_9_gram862_right : Option (Grid 11) := box17503_9_gram862_rightRows.map Grid.ofRows
private theorem box17503_9_gram862_right_eq : splitChild? row17503Orientation.signs box17503_9_gram862_run0 0 0 8 10 (-123071375937893) true = box17503_9_gram862_right := by decide +kernel

private def box17503_9_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram862_left.bind (run row17503Orientation.signs 6 0x6194903164a9a94191a8a285))).map Grid.toRows)
private def box17503_9_gram863_run0 : Option (Grid 11) := box17503_9_gram863_run0Rows.map Grid.ofRows
private theorem box17503_9_gram863_run0_eq : (box17503_9_gram862_left.bind (run row17503Orientation.signs 6 0x6194903164a9a94191a8a285)) = box17503_9_gram863_run0 := by decide +kernel

private theorem box17503_9_gram863_run : box17503_9_gram862_left.bind (run row17503Orientation.signs 6 0x6194903164a9a94191a8a285) = box17503_9_gram863_run0 :=
  box17503_9_gram863_run0_eq

private def box17503_9_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram863_run0 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram863_left : Option (Grid 11) := box17503_9_gram863_leftRows.map Grid.ofRows
private theorem box17503_9_gram863_left_eq : splitChild? row17503Orientation.signs box17503_9_gram863_run0 0 0 1 8 (174126806918569) false = box17503_9_gram863_left := by decide +kernel

private def box17503_9_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram863_run0 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram863_right : Option (Grid 11) := box17503_9_gram863_rightRows.map Grid.ofRows
private theorem box17503_9_gram863_right_eq : splitChild? row17503Orientation.signs box17503_9_gram863_run0 0 0 1 8 (174126806918569) true = box17503_9_gram863_right := by decide +kernel

private def box17503_9_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram863_left.bind (run row17503Orientation.signs 8 0x519895a895a3a37153a8718387a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram864_run0 : Option (Grid 11) := box17503_9_gram864_run0Rows.map Grid.ofRows
private theorem box17503_9_gram864_run0_eq : (box17503_9_gram863_left.bind (run row17503Orientation.signs 8 0x519895a895a3a37153a8718387a1a3819381a0818031)) = box17503_9_gram864_run0 := by decide +kernel

private def box17503_9_gram864_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram864_run0.bind (run row17503Orientation.signs 3 0x519895a895a3))).map Grid.toRows)
private def box17503_9_gram864_run8 : Option (Grid 11) := box17503_9_gram864_run8Rows.map Grid.ofRows
private theorem box17503_9_gram864_run8_eq : (box17503_9_gram864_run0.bind (run row17503Orientation.signs 3 0x519895a895a3)) = box17503_9_gram864_run8 := by decide +kernel

private theorem box17503_9_gram864_run : box17503_9_gram863_left.bind (run row17503Orientation.signs 11 0x519895a895a3a37153a8718387a1a3819381a0818031) = box17503_9_gram864_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x519895a895a3a37153a8718387a1a3819381a0818031 box17503_9_gram864_run0_eq (box17503_9_gram864_run8_eq)

private def box17503_9_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram864_run8 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram864_left : Option (Grid 11) := box17503_9_gram864_leftRows.map Grid.ofRows
private theorem box17503_9_gram864_left_eq : splitChild? row17503Orientation.signs box17503_9_gram864_run8 0 0 1 10 (135645544046627) false = box17503_9_gram864_left := by decide +kernel

private def box17503_9_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram864_run8 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram864_right : Option (Grid 11) := box17503_9_gram864_rightRows.map Grid.ofRows
private theorem box17503_9_gram864_right_eq : splitChild? row17503Orientation.signs box17503_9_gram864_run8 0 0 1 10 (135645544046627) true = box17503_9_gram864_right := by decide +kernel

private def box17503_9_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram864_left.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8508497a175a184a154a170a140a1a941))).map Grid.toRows)
private def box17503_9_gram865_run0 : Option (Grid 11) := box17503_9_gram865_run0Rows.map Grid.ofRows
private theorem box17503_9_gram865_run0_eq : (box17503_9_gram864_left.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8508497a175a184a154a170a140a1a941)) = box17503_9_gram865_run0 := by decide +kernel

private def box17503_9_gram865_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram865_run0.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8))).map Grid.toRows)
private def box17503_9_gram865_run8 : Option (Grid 11) := box17503_9_gram865_run8Rows.map Grid.ofRows
private theorem box17503_9_gram865_run8_eq : (box17503_9_gram865_run0.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8)) = box17503_9_gram865_run8 := by decide +kernel

private def box17503_9_gram865_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram865_run8.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a165714031648061205198))).map Grid.toRows)
private def box17503_9_gram865_run16 : Option (Grid 11) := box17503_9_gram865_run16Rows.map Grid.ofRows
private theorem box17503_9_gram865_run16_eq : (box17503_9_gram865_run8.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a165714031648061205198)) = box17503_9_gram865_run16 := by decide +kernel

private def box17503_9_gram865_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram865_run16.bind (run row17503Orientation.signs 8 0x86308610631060846152605265718630612063105098907661946084605286716571648061206194))).map Grid.toRows)
private def box17503_9_gram865_run24 : Option (Grid 11) := box17503_9_gram865_run24Rows.map Grid.ofRows
private theorem box17503_9_gram865_run24_eq : (box17503_9_gram865_run16.bind (run row17503Orientation.signs 8 0x86308610631060846152605265718630612063105098907661946084605286716571648061206194)) = box17503_9_gram865_run24 := by decide +kernel

private def box17503_9_gram865_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram865_run24.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076))).map Grid.toRows)
private def box17503_9_gram865_run32 : Option (Grid 11) := box17503_9_gram865_run32Rows.map Grid.ofRows
private theorem box17503_9_gram865_run32_eq : (box17503_9_gram865_run24.bind (run row17503Orientation.signs 8 0x863086106310608461526052657186306120631050989076)) = box17503_9_gram865_run32 := by decide +kernel

private def box17503_9_gram865_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram865_run32.bind (run row17503Orientation.signs 4 0x8630861063106084))).map Grid.toRows)
private def box17503_9_gram865_run40 : Option (Grid 11) := box17503_9_gram865_run40Rows.map Grid.ofRows
private theorem box17503_9_gram865_run40_eq : (box17503_9_gram865_run32.bind (run row17503Orientation.signs 4 0x8630861063106084)) = box17503_9_gram865_run40 := by decide +kernel

private theorem box17503_9_gram865_run : box17503_9_gram864_left.bind (run row17503Orientation.signs 44 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8508497a175a184a154a170a140a1a941) = box17503_9_gram865_run40 :=
  run_from_eq row17503Orientation.signs 8 36 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8508497a175a184a154a170a140a1a941 box17503_9_gram865_run0_eq (run_from_eq row17503Orientation.signs 8 28 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8 box17503_9_gram865_run8_eq (run_from_eq row17503Orientation.signs 8 20 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a165714031648061205198 box17503_9_gram865_run16_eq (run_from_eq row17503Orientation.signs 8 12 0x86308610631060846152605265718630612063105098907661946084605286716571648061206194 box17503_9_gram865_run24_eq (run_from_eq row17503Orientation.signs 8 4 0x863086106310608461526052657186306120631050989076 box17503_9_gram865_run32_eq (box17503_9_gram865_run40_eq)))))

def box17503_9_gram865 : Tree 11 := .close 44 0x863086106310608461526052657186306120631050989076619460846052867165716480612061945084605254a1657140316480612051986194605243818671657164a961a995a8508497a175a184a154a170a140a1a941
private theorem box17503_9_gram865_checked : box17503_9_gram865.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram864_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram865_run (by decide +kernel)

private def box17503_9_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram864_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a8519891a4508487a184a154a140a1a081a941))).map Grid.toRows)
private def box17503_9_gram866_run0 : Option (Grid 11) := box17503_9_gram866_run0Rows.map Grid.ofRows
private theorem box17503_9_gram866_run0_eq : (box17503_9_gram864_right.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a8519891a4508487a184a154a140a1a081a941)) = box17503_9_gram866_run0 := by decide +kernel

private def box17503_9_gram866_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram866_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a85198))).map Grid.toRows)
private def box17503_9_gram866_run8 : Option (Grid 11) := box17503_9_gram866_run8Rows.map Grid.ofRows
private theorem box17503_9_gram866_run8_eq : (box17503_9_gram866_run0.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a85198)) = box17503_9_gram866_run8 := by decide +kernel

private def box17503_9_gram866_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram866_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571))).map Grid.toRows)
private def box17503_9_gram866_run16 : Option (Grid 11) := box17503_9_gram866_run16Rows.map Grid.ofRows
private theorem box17503_9_gram866_run16_eq : (box17503_9_gram866_run8.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571)) = box17503_9_gram866_run16 := by decide +kernel

private def box17503_9_gram866_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram866_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a8519861946084))).map Grid.toRows)
private def box17503_9_gram866_run24 : Option (Grid 11) := box17503_9_gram866_run24Rows.map Grid.ofRows
private theorem box17503_9_gram866_run24_eq : (box17503_9_gram866_run16.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690213032a981a961a993a8519861946084)) = box17503_9_gram866_run24 := by decide +kernel

private def box17503_9_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram866_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690))).map Grid.toRows)
private def box17503_9_gram866_run32 : Option (Grid 11) := box17503_9_gram866_run32Rows.map Grid.ofRows
private theorem box17503_9_gram866_run32_eq : (box17503_9_gram866_run24.bind (run row17503Orientation.signs 8 0x9062605292a160816571a251903180318690)) = box17503_9_gram866_run32 := by decide +kernel

private def box17503_9_gram866_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram866_run32.bind (run row17503Orientation.signs 1 0x9062))).map Grid.toRows)
private def box17503_9_gram866_run40 : Option (Grid 11) := box17503_9_gram866_run40Rows.map Grid.ofRows
private theorem box17503_9_gram866_run40_eq : (box17503_9_gram866_run32.bind (run row17503Orientation.signs 1 0x9062)) = box17503_9_gram866_run40 := by decide +kernel

private theorem box17503_9_gram866_run : box17503_9_gram864_right.bind (run row17503Orientation.signs 41 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a8519891a4508487a184a154a140a1a081a941) = box17503_9_gram866_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a8519891a4508487a184a154a140a1a081a941 box17503_9_gram866_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a85198 box17503_9_gram866_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571 box17503_9_gram866_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x9062605292a160816571a251903180318690213032a981a961a993a8519861946084 box17503_9_gram866_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x9062605292a160816571a251903180318690 box17503_9_gram866_run32_eq (box17503_9_gram866_run40_eq)))))

def box17503_9_gram866 : Tree 11 := .close 41 0x9062605292a160816571a251903180318690213032a981a961a993a85198619460845084605254a18491a391938186716571a941903164a961a995a875a891a8519891a4508487a184a154a140a1a081a941
private theorem box17503_9_gram866_checked : box17503_9_gram866.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram864_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram866_run (by decide +kernel)

def box17503_9_gram864 : Tree 11 := .split 11 0x519895a895a3a37153a8718387a1a3819381a0818031 1 10 (135645544046627) box17503_9_gram865 box17503_9_gram866
private theorem box17503_9_gram864_checked : box17503_9_gram864.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram863_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram864_run box17503_9_gram864_left_eq box17503_9_gram864_right_eq box17503_9_gram865_checked box17503_9_gram866_checked

private def box17503_9_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram863_right.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_9_gram867_run0 : Option (Grid 11) := box17503_9_gram867_run0Rows.map Grid.ofRows
private theorem box17503_9_gram867_run0_eq : (box17503_9_gram863_right.bind (run row17503Orientation.signs 1 0xa081)) = box17503_9_gram867_run0 := by decide +kernel

private theorem box17503_9_gram867_run : box17503_9_gram863_right.bind (run row17503Orientation.signs 1 0xa081) = box17503_9_gram867_run0 :=
  box17503_9_gram867_run0_eq

def box17503_9_gram867 : Tree 11 := .close 1 0xa081
private theorem box17503_9_gram867_checked : box17503_9_gram867.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram863_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram867_run (by decide +kernel)

def box17503_9_gram863 : Tree 11 := .split 6 0x6194903164a9a94191a8a285 1 8 (174126806918569) box17503_9_gram864 box17503_9_gram867
private theorem box17503_9_gram863_checked : box17503_9_gram863.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram862_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram863_run box17503_9_gram863_left_eq box17503_9_gram863_right_eq box17503_9_gram864_checked box17503_9_gram867_checked

private theorem box17503_9_gram868_run : box17503_9_gram862_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram862_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram862_right

private def box17503_9_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram862_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram868_left : Option (Grid 11) := box17503_9_gram868_leftRows.map Grid.ofRows
private theorem box17503_9_gram868_left_eq : splitChild? row17503Orientation.signs box17503_9_gram862_right 0 0 1 8 (174126806918569) false = box17503_9_gram868_left := by decide +kernel

private def box17503_9_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram862_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram868_right : Option (Grid 11) := box17503_9_gram868_rightRows.map Grid.ofRows
private theorem box17503_9_gram868_right_eq : splitChild? row17503Orientation.signs box17503_9_gram862_right 0 0 1 8 (174126806918569) true = box17503_9_gram868_right := by decide +kernel

private def box17503_9_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram868_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_9_gram869_run0 : Option (Grid 11) := box17503_9_gram869_run0Rows.map Grid.ofRows
private theorem box17503_9_gram869_run0_eq : (box17503_9_gram868_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_9_gram869_run0 := by decide +kernel

private theorem box17503_9_gram869_run : box17503_9_gram868_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_9_gram869_run0 :=
  box17503_9_gram869_run0_eq

private def box17503_9_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram869_run0 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram869_left : Option (Grid 11) := box17503_9_gram869_leftRows.map Grid.ofRows
private theorem box17503_9_gram869_left_eq : splitChild? row17503Orientation.signs box17503_9_gram869_run0 0 0 1 10 (135645544046627) false = box17503_9_gram869_left := by decide +kernel

private def box17503_9_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram869_run0 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram869_right : Option (Grid 11) := box17503_9_gram869_rightRows.map Grid.ofRows
private theorem box17503_9_gram869_right_eq : splitChild? row17503Orientation.signs box17503_9_gram869_run0 0 0 1 10 (135645544046627) true = box17503_9_gram869_right := by decide +kernel

private theorem box17503_9_gram870_run : box17503_9_gram869_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram869_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram869_left

private def box17503_9_gram870_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram869_left 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram870_left : Option (Grid 11) := box17503_9_gram870_leftRows.map Grid.ofRows
private theorem box17503_9_gram870_left_eq : splitChild? row17503Orientation.signs box17503_9_gram869_left 0 0 8 10 (-110497207829158) false = box17503_9_gram870_left := by decide +kernel

private def box17503_9_gram870_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram869_left 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram870_right : Option (Grid 11) := box17503_9_gram870_rightRows.map Grid.ofRows
private theorem box17503_9_gram870_right_eq : splitChild? row17503Orientation.signs box17503_9_gram869_left 0 0 8 10 (-110497207829158) true = box17503_9_gram870_right := by decide +kernel

private def box17503_9_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram870_left.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a94153a891a851a884a1a381))).map Grid.toRows)
private def box17503_9_gram871_run0 : Option (Grid 11) := box17503_9_gram871_run0Rows.map Grid.ofRows
private theorem box17503_9_gram871_run0_eq : (box17503_9_gram870_left.bind (run row17503Orientation.signs 8 0x95a8954354a193814381a94153a891a851a884a1a381)) = box17503_9_gram871_run0 := by decide +kernel

private def box17503_9_gram871_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram871_run0.bind (run row17503Orientation.signs 3 0x95a8954354a1))).map Grid.toRows)
private def box17503_9_gram871_run8 : Option (Grid 11) := box17503_9_gram871_run8Rows.map Grid.ofRows
private theorem box17503_9_gram871_run8_eq : (box17503_9_gram871_run0.bind (run row17503Orientation.signs 3 0x95a8954354a1)) = box17503_9_gram871_run8 := by decide +kernel

private theorem box17503_9_gram871_run : box17503_9_gram870_left.bind (run row17503Orientation.signs 11 0x95a8954354a193814381a94153a891a851a884a1a381) = box17503_9_gram871_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x95a8954354a193814381a94153a891a851a884a1a381 box17503_9_gram871_run0_eq (box17503_9_gram871_run8_eq)

private def box17503_9_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram871_run8 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram871_left : Option (Grid 11) := box17503_9_gram871_leftRows.map Grid.ofRows
private theorem box17503_9_gram871_left_eq : splitChild? row17503Orientation.signs box17503_9_gram871_run8 0 0 1 8 (161932018082701) false = box17503_9_gram871_left := by decide +kernel

private def box17503_9_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram871_run8 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram871_right : Option (Grid 11) := box17503_9_gram871_rightRows.map Grid.ofRows
private theorem box17503_9_gram871_right_eq : splitChild? row17503Orientation.signs box17503_9_gram871_run8 0 0 1 8 (161932018082701) true = box17503_9_gram871_right := by decide +kernel

private def box17503_9_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram871_left.bind (run row17503Orientation.signs 4 0x5198718387a18031))).map Grid.toRows)
private def box17503_9_gram872_run0 : Option (Grid 11) := box17503_9_gram872_run0Rows.map Grid.ofRows
private theorem box17503_9_gram872_run0_eq : (box17503_9_gram871_left.bind (run row17503Orientation.signs 4 0x5198718387a18031)) = box17503_9_gram872_run0 := by decide +kernel

private theorem box17503_9_gram872_run : box17503_9_gram871_left.bind (run row17503Orientation.signs 4 0x5198718387a18031) = box17503_9_gram872_run0 :=
  box17503_9_gram872_run0_eq

private def box17503_9_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram872_run0 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram872_left : Option (Grid 11) := box17503_9_gram872_leftRows.map Grid.ofRows
private theorem box17503_9_gram872_left_eq : splitChild? row17503Orientation.signs box17503_9_gram872_run0 0 0 1 10 (129358459992259) false = box17503_9_gram872_left := by decide +kernel

private def box17503_9_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram872_run0 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram872_right : Option (Grid 11) := box17503_9_gram872_rightRows.map Grid.ofRows
private theorem box17503_9_gram872_right_eq : splitChild? row17503Orientation.signs box17503_9_gram872_run0 0 0 1 10 (129358459992259) true = box17503_9_gram872_right := by decide +kernel

private def box17503_9_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram872_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a097a175a1a081a031a381a251))).map Grid.toRows)
private def box17503_9_gram873_run0 : Option (Grid 11) := box17503_9_gram873_run0Rows.map Grid.ofRows
private theorem box17503_9_gram873_run0_eq : (box17503_9_gram872_left.bind (run row17503Orientation.signs 8 0x312032a921a99276a251725121a097a175a1a081a031a381a251)) = box17503_9_gram873_run0 := by decide +kernel

private def box17503_9_gram873_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram873_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251))).map Grid.toRows)
private def box17503_9_gram873_run8 : Option (Grid 11) := box17503_9_gram873_run8Rows.map Grid.ofRows
private theorem box17503_9_gram873_run8_eq : (box17503_9_gram873_run0.bind (run row17503Orientation.signs 5 0x312032a921a99276a251)) = box17503_9_gram873_run8 := by decide +kernel

private theorem box17503_9_gram873_run : box17503_9_gram872_left.bind (run row17503Orientation.signs 13 0x312032a921a99276a251725121a097a175a1a081a031a381a251) = box17503_9_gram873_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x312032a921a99276a251725121a097a175a1a081a031a381a251 box17503_9_gram873_run0_eq (box17503_9_gram873_run8_eq)

def box17503_9_gram873 : Tree 11 := .close 13 0x312032a921a99276a251725121a097a175a1a081a031a381a251
private theorem box17503_9_gram873_checked : box17503_9_gram873.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram872_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram873_run (by decide +kernel)

private def box17503_9_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram872_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram874_run0 : Option (Grid 11) := box17503_9_gram874_run0Rows.map Grid.ofRows
private theorem box17503_9_gram874_run0_eq : (box17503_9_gram872_right.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081)) = box17503_9_gram874_run0 := by decide +kernel

private def box17503_9_gram874_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram874_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a850a85198))).map Grid.toRows)
private def box17503_9_gram874_run8 : Option (Grid 11) := box17503_9_gram874_run8Rows.map Grid.ofRows
private theorem box17503_9_gram874_run8_eq : (box17503_9_gram874_run0.bind (run row17503Orientation.signs 8 0x312032a921a9927697a19381a2517251a941215091a851a850a85198)) = box17503_9_gram874_run8 := by decide +kernel

private def box17503_9_gram874_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram874_run8.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381))).map Grid.toRows)
private def box17503_9_gram874_run16 : Option (Grid 11) := box17503_9_gram874_run16Rows.map Grid.ofRows
private theorem box17503_9_gram874_run16_eq : (box17503_9_gram874_run8.bind (run row17503Orientation.signs 6 0x312032a921a9927697a19381)) = box17503_9_gram874_run16 := by decide +kernel

private theorem box17503_9_gram874_run : box17503_9_gram872_right.bind (run row17503Orientation.signs 22 0x312032a921a9927697a19381a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081) = box17503_9_gram874_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x312032a921a9927697a19381a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081 box17503_9_gram874_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x312032a921a9927697a19381a2517251a941215091a851a850a85198 box17503_9_gram874_run8_eq (box17503_9_gram874_run16_eq))

def box17503_9_gram874 : Tree 11 := .close 22 0x312032a921a9927697a19381a2517251a941215091a851a850a8519891a47183504387a175a140a1a381a081
private theorem box17503_9_gram874_checked : box17503_9_gram874.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram872_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram874_run (by decide +kernel)

def box17503_9_gram872 : Tree 11 := .split 4 0x5198718387a18031 1 10 (129358459992259) box17503_9_gram873 box17503_9_gram874
private theorem box17503_9_gram872_checked : box17503_9_gram872.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram871_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram872_run box17503_9_gram872_left_eq box17503_9_gram872_right_eq box17503_9_gram873_checked box17503_9_gram874_checked

private def box17503_9_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram871_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a85198718387a184a140a1a3814381a08184318031))).map Grid.toRows)
private def box17503_9_gram875_run0 : Option (Grid 11) := box17503_9_gram875_run0Rows.map Grid.ofRows
private theorem box17503_9_gram875_run0_eq : (box17503_9_gram871_right.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a85198718387a184a140a1a3814381a08184318031)) = box17503_9_gram875_run0 := by decide +kernel

private def box17503_9_gram875_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram875_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a851987183))).map Grid.toRows)
private def box17503_9_gram875_run8 : Option (Grid 11) := box17503_9_gram875_run8Rows.map Grid.ofRows
private theorem box17503_9_gram875_run8_eq : (box17503_9_gram875_run0.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a851987183)) = box17503_9_gram875_run8 := by decide +kernel

private def box17503_9_gram875_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram875_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a19381))).map Grid.toRows)
private def box17503_9_gram875_run16 : Option (Grid 11) := box17503_9_gram875_run16Rows.map Grid.ofRows
private theorem box17503_9_gram875_run16_eq : (box17503_9_gram875_run8.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a19381)) = box17503_9_gram875_run16 := by decide +kernel

private def box17503_9_gram875_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram875_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251))).map Grid.toRows)
private def box17503_9_gram875_run24 : Option (Grid 11) := box17503_9_gram875_run24Rows.map Grid.ofRows
private theorem box17503_9_gram875_run24_eq : (box17503_9_gram875_run16.bind (run row17503Orientation.signs 8 0x321032a99276217661526571a2517251213032103295619475a192a1a251)) = box17503_9_gram875_run24 := by decide +kernel

private def box17503_9_gram875_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram875_run24.bind (run row17503Orientation.signs 7 0x321032a99276217661526571a251))).map Grid.toRows)
private def box17503_9_gram875_run32 : Option (Grid 11) := box17503_9_gram875_run32Rows.map Grid.ofRows
private theorem box17503_9_gram875_run32_eq : (box17503_9_gram875_run24.bind (run row17503Orientation.signs 7 0x321032a99276217661526571a251)) = box17503_9_gram875_run32 := by decide +kernel

private theorem box17503_9_gram875_run : box17503_9_gram871_right.bind (run row17503Orientation.signs 39 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a85198718387a184a140a1a3814381a08184318031) = box17503_9_gram875_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a85198718387a184a140a1a3814381a08184318031 box17503_9_gram875_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a851987183 box17503_9_gram875_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a19381 box17503_9_gram875_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a99276217661526571a2517251213032103295619475a192a1a251 box17503_9_gram875_run24_eq (box17503_9_gram875_run32_eq))))

def box17503_9_gram875 : Tree 11 := .close 39 0x321032a99276217661526571a2517251213032103295619475a192a1a251215064a995a85198504397a154a193814381a941403153a891a851a85198718387a184a140a1a3814381a08184318031
private theorem box17503_9_gram875_checked : box17503_9_gram875.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram871_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram875_run (by decide +kernel)

def box17503_9_gram871 : Tree 11 := .split 11 0x95a8954354a193814381a94153a891a851a884a1a381 1 8 (161932018082701) box17503_9_gram872 box17503_9_gram875
private theorem box17503_9_gram871_checked : box17503_9_gram871.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram870_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram871_run box17503_9_gram871_left_eq box17503_9_gram871_right_eq box17503_9_gram872_checked box17503_9_gram875_checked

private def box17503_9_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram870_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8))).map Grid.toRows)
private def box17503_9_gram876_run0 : Option (Grid 11) := box17503_9_gram876_run0Rows.map Grid.ofRows
private theorem box17503_9_gram876_run0_eq : (box17503_9_gram870_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8)) = box17503_9_gram876_run0 := by decide +kernel

private theorem box17503_9_gram876_run : box17503_9_gram870_right.bind (run row17503Orientation.signs 5 0x90319381a94175a891a8) = box17503_9_gram876_run0 :=
  box17503_9_gram876_run0_eq

private def box17503_9_gram876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram876_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram876_left : Option (Grid 11) := box17503_9_gram876_leftRows.map Grid.ofRows
private theorem box17503_9_gram876_left_eq : splitChild? row17503Orientation.signs box17503_9_gram876_run0 0 0 1 8 (161932018082701) false = box17503_9_gram876_left := by decide +kernel

private def box17503_9_gram876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram876_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram876_right : Option (Grid 11) := box17503_9_gram876_rightRows.map Grid.ofRows
private theorem box17503_9_gram876_right_eq : splitChild? row17503Orientation.signs box17503_9_gram876_run0 0 0 1 8 (161932018082701) true = box17503_9_gram876_right := by decide +kernel

private def box17503_9_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram876_left.bind (run row17503Orientation.signs 8 0x82a0a251215050a87453954375a154a14381a081a03153a851a884a1a38193818031))).map Grid.toRows)
private def box17503_9_gram877_run0 : Option (Grid 11) := box17503_9_gram877_run0Rows.map Grid.ofRows
private theorem box17503_9_gram877_run0_eq : (box17503_9_gram876_left.bind (run row17503Orientation.signs 8 0x82a0a251215050a87453954375a154a14381a081a03153a851a884a1a38193818031)) = box17503_9_gram877_run0 := by decide +kernel

private def box17503_9_gram877_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram877_run0.bind (run row17503Orientation.signs 8 0x82a0a251215050a87453954375a154a14381))).map Grid.toRows)
private def box17503_9_gram877_run8 : Option (Grid 11) := box17503_9_gram877_run8Rows.map Grid.ofRows
private theorem box17503_9_gram877_run8_eq : (box17503_9_gram877_run0.bind (run row17503Orientation.signs 8 0x82a0a251215050a87453954375a154a14381)) = box17503_9_gram877_run8 := by decide +kernel

private def box17503_9_gram877_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram877_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_9_gram877_run16 : Option (Grid 11) := box17503_9_gram877_run16Rows.map Grid.ofRows
private theorem box17503_9_gram877_run16_eq : (box17503_9_gram877_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_9_gram877_run16 := by decide +kernel

private theorem box17503_9_gram877_run : box17503_9_gram876_left.bind (run row17503Orientation.signs 17 0x82a0a251215050a87453954375a154a14381a081a03153a851a884a1a38193818031) = box17503_9_gram877_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a0a251215050a87453954375a154a14381a081a03153a851a884a1a38193818031 box17503_9_gram877_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a0a251215050a87453954375a154a14381 box17503_9_gram877_run8_eq (box17503_9_gram877_run16_eq))

private def box17503_9_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram877_run16 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram877_left : Option (Grid 11) := box17503_9_gram877_leftRows.map Grid.ofRows
private theorem box17503_9_gram877_left_eq : splitChild? row17503Orientation.signs box17503_9_gram877_run16 0 0 8 10 (-104210123774790) false = box17503_9_gram877_left := by decide +kernel

private def box17503_9_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram877_run16 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram877_right : Option (Grid 11) := box17503_9_gram877_rightRows.map Grid.ofRows
private theorem box17503_9_gram877_right_eq : splitChild? row17503Orientation.signs box17503_9_gram877_run16 0 0 8 10 (-104210123774790) true = box17503_9_gram877_right := by decide +kernel

private def box17503_9_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram877_left.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a053a891a851a8a28587a184a1a381a081))).map Grid.toRows)
private def box17503_9_gram878_run0 : Option (Grid 11) := box17503_9_gram878_run0Rows.map Grid.ofRows
private theorem box17503_9_gram878_run0_eq : (box17503_9_gram877_left.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a053a891a851a8a28587a184a1a381a081)) = box17503_9_gram878_run0 := by decide +kernel

private def box17503_9_gram878_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run0.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a0))).map Grid.toRows)
private def box17503_9_gram878_run8 : Option (Grid 11) := box17503_9_gram878_run8Rows.map Grid.ofRows
private theorem box17503_9_gram878_run8_eq : (box17503_9_gram878_run0.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a0)) = box17503_9_gram878_run8 := by decide +kernel

private def box17503_9_gram878_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run8.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a1325121303210))).map Grid.toRows)
private def box17503_9_gram878_run16 : Option (Grid 11) := box17503_9_gram878_run16Rows.map Grid.ofRows
private theorem box17503_9_gram878_run16_eq : (box17503_9_gram878_run8.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a1325121303210)) = box17503_9_gram878_run16 := by decide +kernel

private def box17503_9_gram878_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run16.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a94182319180))).map Grid.toRows)
private def box17503_9_gram878_run24 : Option (Grid 11) := box17503_9_gram878_run24Rows.map Grid.ofRows
private theorem box17503_9_gram878_run24_eq : (box17503_9_gram878_run16.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a94182319180)) = box17503_9_gram878_run24 := by decide +kernel

private def box17503_9_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run24.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762))).map Grid.toRows)
private def box17503_9_gram878_run32 : Option (Grid 11) := box17503_9_gram878_run32Rows.map Grid.ofRows
private theorem box17503_9_gram878_run32_eq : (box17503_9_gram878_run24.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762)) = box17503_9_gram878_run32 := by decide +kernel

private def box17503_9_gram878_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run32.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a9418231))).map Grid.toRows)
private def box17503_9_gram878_run40 : Option (Grid 11) := box17503_9_gram878_run40Rows.map Grid.ofRows
private theorem box17503_9_gram878_run40_eq : (box17503_9_gram878_run32.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a9418231)) = box17503_9_gram878_run40 := by decide +kernel

private def box17503_9_gram878_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run40.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276))).map Grid.toRows)
private def box17503_9_gram878_run48 : Option (Grid 11) := box17503_9_gram878_run48Rows.map Grid.ofRows
private theorem box17503_9_gram878_run48_eq : (box17503_9_gram878_run40.bind (run row17503Orientation.signs 8 0xa142a291a251a94191802130321032a993a84276)) = box17503_9_gram878_run48 := by decide +kernel

private def box17503_9_gram878_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram878_run48.bind (run row17503Orientation.signs 2 0xa142a291))).map Grid.toRows)
private def box17503_9_gram878_run56 : Option (Grid 11) := box17503_9_gram878_run56Rows.map Grid.ofRows
private theorem box17503_9_gram878_run56_eq : (box17503_9_gram878_run48.bind (run row17503Orientation.signs 2 0xa142a291)) = box17503_9_gram878_run56 := by decide +kernel

private theorem box17503_9_gram878_run : box17503_9_gram877_left.bind (run row17503Orientation.signs 58 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a053a891a851a8a28587a184a1a381a081) = box17503_9_gram878_run56 :=
  run_from_eq row17503Orientation.signs 8 50 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a053a891a851a8a28587a184a1a381a081 box17503_9_gram878_run0_eq (run_from_eq row17503Orientation.signs 8 42 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a0 box17503_9_gram878_run8_eq (run_from_eq row17503Orientation.signs 8 34 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a1325121303210 box17503_9_gram878_run16_eq (run_from_eq row17503Orientation.signs 8 26 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a94182319180 box17503_9_gram878_run24_eq (run_from_eq row17503Orientation.signs 8 18 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762 box17503_9_gram878_run32_eq (run_from_eq row17503Orientation.signs 8 10 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a9418231 box17503_9_gram878_run40_eq (run_from_eq row17503Orientation.signs 8 2 0xa142a291a251a94191802130321032a993a84276 box17503_9_gram878_run48_eq (box17503_9_gram878_run56_eq)))))))

def box17503_9_gram878 : Tree 11 := .close 58 0xa142a291a251a94191802130321032a993a84276a28590a2905274a192a14251a941823191802130321064a932a97296a2859762905292a19381a2517251a9418231918021303210905275a192a132512130321095a87183a943938143819081325121a053a891a851a8a28587a184a1a381a081
private theorem box17503_9_gram878_checked : box17503_9_gram878.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram877_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram878_run (by decide +kernel)

private def box17503_9_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram877_right.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a095a8a285a94384a140a1a381a08182a0))).map Grid.toRows)
private def box17503_9_gram879_run0 : Option (Grid 11) := box17503_9_gram879_run0Rows.map Grid.ofRows
private theorem box17503_9_gram879_run0_eq : (box17503_9_gram877_right.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a095a8a285a94384a140a1a381a08182a0)) = box17503_9_gram879_run0 := by decide +kernel

private def box17503_9_gram879_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram879_run0.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a0))).map Grid.toRows)
private def box17503_9_gram879_run8 : Option (Grid 11) := box17503_9_gram879_run8Rows.map Grid.ofRows
private theorem box17503_9_gram879_run8_eq : (box17503_9_gram879_run0.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a0)) = box17503_9_gram879_run8 := by decide +kernel

private def box17503_9_gram879_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram879_run8.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a941))).map Grid.toRows)
private def box17503_9_gram879_run16 : Option (Grid 11) := box17503_9_gram879_run16Rows.map Grid.ofRows
private theorem box17503_9_gram879_run16_eq : (box17503_9_gram879_run8.bind (run row17503Orientation.signs 8 0x804380414310409890a2905292a1a941)) = box17503_9_gram879_run16 := by decide +kernel

private theorem box17503_9_gram879_run : box17503_9_gram877_right.bind (run row17503Orientation.signs 24 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a095a8a285a94384a140a1a381a08182a0) = box17503_9_gram879_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a095a8a285a94384a140a1a381a08182a0 box17503_9_gram879_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a0 box17503_9_gram879_run8_eq (box17503_9_gram879_run16_eq))

def box17503_9_gram879 : Tree 11 := .close 24 0x804380414310409890a2905292a1a94121a09180a285905292a1908182a021a095a8a285a94384a140a1a381a08182a0
private theorem box17503_9_gram879_checked : box17503_9_gram879.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram877_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram879_run (by decide +kernel)

def box17503_9_gram877 : Tree 11 := .split 17 0x82a0a251215050a87453954375a154a14381a081a03153a851a884a1a38193818031 8 10 (-104210123774790) box17503_9_gram878 box17503_9_gram879
private theorem box17503_9_gram877_checked : box17503_9_gram877.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram876_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram877_run box17503_9_gram877_left_eq box17503_9_gram877_right_eq box17503_9_gram878_checked box17503_9_gram879_checked

private def box17503_9_gram880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram876_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a8718387a184a1a3818031))).map Grid.toRows)
private def box17503_9_gram880_run0 : Option (Grid 11) := box17503_9_gram880_run0Rows.map Grid.ofRows
private theorem box17503_9_gram880_run0_eq : (box17503_9_gram876_right.bind (run row17503Orientation.signs 8 0x5198954354a19381438153a891a851a8718387a184a1a3818031)) = box17503_9_gram880_run0 := by decide +kernel

private def box17503_9_gram880_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram880_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381))).map Grid.toRows)
private def box17503_9_gram880_run8 : Option (Grid 11) := box17503_9_gram880_run8Rows.map Grid.ofRows
private theorem box17503_9_gram880_run8_eq : (box17503_9_gram880_run0.bind (run row17503Orientation.signs 5 0x5198954354a193814381)) = box17503_9_gram880_run8 := by decide +kernel

private theorem box17503_9_gram880_run : box17503_9_gram876_right.bind (run row17503Orientation.signs 13 0x5198954354a19381438153a891a851a8718387a184a1a3818031) = box17503_9_gram880_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x5198954354a19381438153a891a851a8718387a184a1a3818031 box17503_9_gram880_run0_eq (box17503_9_gram880_run8_eq)

private def box17503_9_gram880_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram880_run8 0 0 8 10 (-104210123774790) false).map Grid.toRows)
private def box17503_9_gram880_left : Option (Grid 11) := box17503_9_gram880_leftRows.map Grid.ofRows
private theorem box17503_9_gram880_left_eq : splitChild? row17503Orientation.signs box17503_9_gram880_run8 0 0 8 10 (-104210123774790) false = box17503_9_gram880_left := by decide +kernel

private def box17503_9_gram880_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram880_run8 0 0 8 10 (-104210123774790) true).map Grid.toRows)
private def box17503_9_gram880_right : Option (Grid 11) := box17503_9_gram880_rightRows.map Grid.ofRows
private theorem box17503_9_gram880_right_eq : splitChild? row17503Orientation.signs box17503_9_gram880_run8 0 0 8 10 (-104210123774790) true = box17503_9_gram880_right := by decide +kernel

private def box17503_9_gram881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram880_left.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941503153a891a861a851a8718387a1a381))).map Grid.toRows)
private def box17503_9_gram881_run0 : Option (Grid 11) := box17503_9_gram881_run0Rows.map Grid.ofRows
private theorem box17503_9_gram881_run0_eq : (box17503_9_gram880_left.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941503153a891a861a851a8718387a1a381)) = box17503_9_gram881_run0 := by decide +kernel

private def box17503_9_gram881_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram881_run0.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941))).map Grid.toRows)
private def box17503_9_gram881_run8 : Option (Grid 11) := box17503_9_gram881_run8Rows.map Grid.ofRows
private theorem box17503_9_gram881_run8_eq : (box17503_9_gram881_run0.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941)) = box17503_9_gram881_run8 := by decide +kernel

private def box17503_9_gram881_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram881_run8.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a251))).map Grid.toRows)
private def box17503_9_gram881_run16 : Option (Grid 11) := box17503_9_gram881_run16Rows.map Grid.ofRows
private theorem box17503_9_gram881_run16_eq : (box17503_9_gram881_run8.bind (run row17503Orientation.signs 8 0x217661946152725164802130605286716571325121303295619475a192a1a251)) = box17503_9_gram881_run16 := by decide +kernel

private def box17503_9_gram881_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram881_run16.bind (run row17503Orientation.signs 8 0x21766194615272516480213060528671))).map Grid.toRows)
private def box17503_9_gram881_run24 : Option (Grid 11) := box17503_9_gram881_run24Rows.map Grid.ofRows
private theorem box17503_9_gram881_run24_eq : (box17503_9_gram881_run16.bind (run row17503Orientation.signs 8 0x21766194615272516480213060528671)) = box17503_9_gram881_run24 := by decide +kernel

private theorem box17503_9_gram881_run : box17503_9_gram880_left.bind (run row17503Orientation.signs 32 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941503153a891a861a851a8718387a1a381) = box17503_9_gram881_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941503153a891a861a851a8718387a1a381 box17503_9_gram881_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941 box17503_9_gram881_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x217661946152725164802130605286716571325121303295619475a192a1a251 box17503_9_gram881_run16_eq (box17503_9_gram881_run24_eq)))

def box17503_9_gram881 : Tree 11 := .close 32 0x217661946152725164802130605286716571325121303295619475a192a1a2514031215064a995a8519893814351a941503153a891a861a851a8718387a1a381
private theorem box17503_9_gram881_checked : box17503_9_gram881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram880_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram881_run (by decide +kernel)

private def box17503_9_gram882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram880_right.bind (run row17503Orientation.signs 3 0x519891a851a8))).map Grid.toRows)
private def box17503_9_gram882_run0 : Option (Grid 11) := box17503_9_gram882_run0Rows.map Grid.ofRows
private theorem box17503_9_gram882_run0_eq : (box17503_9_gram880_right.bind (run row17503Orientation.signs 3 0x519891a851a8)) = box17503_9_gram882_run0 := by decide +kernel

private theorem box17503_9_gram882_run : box17503_9_gram880_right.bind (run row17503Orientation.signs 3 0x519891a851a8) = box17503_9_gram882_run0 :=
  box17503_9_gram882_run0_eq

private def box17503_9_gram882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram882_run0 0 0 1 10 (129358459992259) false).map Grid.toRows)
private def box17503_9_gram882_left : Option (Grid 11) := box17503_9_gram882_leftRows.map Grid.ofRows
private theorem box17503_9_gram882_left_eq : splitChild? row17503Orientation.signs box17503_9_gram882_run0 0 0 1 10 (129358459992259) false = box17503_9_gram882_left := by decide +kernel

private def box17503_9_gram882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram882_run0 0 0 1 10 (129358459992259) true).map Grid.toRows)
private def box17503_9_gram882_right : Option (Grid 11) := box17503_9_gram882_rightRows.map Grid.ofRows
private theorem box17503_9_gram882_right_eq : splitChild? row17503Orientation.signs box17503_9_gram882_run0 0 0 1 10 (129358459992259) true = box17503_9_gram882_right := by decide +kernel

private def box17503_9_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram882_left.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a887a375a184a140a1a381a081a251a941))).map Grid.toRows)
private def box17503_9_gram883_run0 : Option (Grid 11) := box17503_9_gram883_run0Rows.map Grid.ofRows
private theorem box17503_9_gram883_run0_eq : (box17503_9_gram882_left.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a887a375a184a140a1a381a081a251a941)) = box17503_9_gram883_run0 := by decide +kernel

private def box17503_9_gram883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run0.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a8))).map Grid.toRows)
private def box17503_9_gram883_run8 : Option (Grid 11) := box17503_9_gram883_run8Rows.map Grid.ofRows
private theorem box17503_9_gram883_run8_eq : (box17503_9_gram883_run0.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a8)) = box17503_9_gram883_run8 := by decide +kernel

private def box17503_9_gram883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run8.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381))).map Grid.toRows)
private def box17503_9_gram883_run16 : Option (Grid 11) := box17503_9_gram883_run16Rows.map Grid.ofRows
private theorem box17503_9_gram883_run16_eq : (box17503_9_gram883_run8.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381)) = box17503_9_gram883_run16 := by decide +kernel

private def box17503_9_gram883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run16.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a58295))).map Grid.toRows)
private def box17503_9_gram883_run24 : Option (Grid 11) := box17503_9_gram883_run24Rows.map Grid.ofRows
private theorem box17503_9_gram883_run24_eq : (box17503_9_gram883_run16.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a58295)) = box17503_9_gram883_run24 := by decide +kernel

private def box17503_9_gram883_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run24.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a2517251325182315021))).map Grid.toRows)
private def box17503_9_gram883_run32 : Option (Grid 11) := box17503_9_gram883_run32Rows.map Grid.ofRows
private theorem box17503_9_gram883_run32_eq : (box17503_9_gram883_run24.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1908165717261a2517251325182315021)) = box17503_9_gram883_run32 := by decide +kernel

private def box17503_9_gram883_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1))).map Grid.toRows)
private def box17503_9_gram883_run40 : Option (Grid 11) := box17503_9_gram883_run40Rows.map Grid.ofRows
private theorem box17503_9_gram883_run40_eq : (box17503_9_gram883_run32.bind (run row17503Orientation.signs 8 0x80644093645386926592609263729052605292a1)) = box17503_9_gram883_run40 := by decide +kernel

private def box17503_9_gram883_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram883_run40.bind (run row17503Orientation.signs 2 0x80644093))).map Grid.toRows)
private def box17503_9_gram883_run48 : Option (Grid 11) := box17503_9_gram883_run48Rows.map Grid.ofRows
private theorem box17503_9_gram883_run48_eq : (box17503_9_gram883_run40.bind (run row17503Orientation.signs 2 0x80644093)) = box17503_9_gram883_run48 := by decide +kernel

private theorem box17503_9_gram883_run : box17503_9_gram882_left.bind (run row17503Orientation.signs 50 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a887a375a184a140a1a381a081a251a941) = box17503_9_gram883_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a887a375a184a140a1a381a081a251a941 box17503_9_gram883_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a8 box17503_9_gram883_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381 box17503_9_gram883_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a58295 box17503_9_gram883_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x80644093645386926592609263729052605292a1908165717261a2517251325182315021 box17503_9_gram883_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x80644093645386926592609263729052605292a1 box17503_9_gram883_run40_eq (box17503_9_gram883_run48_eq))))))

def box17503_9_gram883 : Tree 11 := .close 50 0x80644093645386926592609263729052605292a1908165717261a251725132518231502121306120321032a87296927682a5829561947183605297a175a154a192a14381a251725121a064a995a853a851a850a887a375a184a140a1a381a081a251a941
private theorem box17503_9_gram883_checked : box17503_9_gram883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram882_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram883_run (by decide +kernel)

private def box17503_9_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram882_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121305198329597a175a192a19381a25195a853a891a851a891a4718387a1a381a941))).map Grid.toRows)
private def box17503_9_gram884_run0 : Option (Grid 11) := box17503_9_gram884_run0Rows.map Grid.ofRows
private theorem box17503_9_gram884_run0_eq : (box17503_9_gram882_right.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121305198329597a175a192a19381a25195a853a891a851a891a4718387a1a381a941)) = box17503_9_gram884_run0 := by decide +kernel

private def box17503_9_gram884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram884_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121305198329597a175a192a19381a25195a8))).map Grid.toRows)
private def box17503_9_gram884_run8 : Option (Grid 11) := box17503_9_gram884_run8Rows.map Grid.ofRows
private theorem box17503_9_gram884_run8_eq : (box17503_9_gram884_run0.bind (run row17503Orientation.signs 8 0x321032a921a99276a251725121305198329597a175a192a19381a25195a8)) = box17503_9_gram884_run8 := by decide +kernel

private def box17503_9_gram884_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram884_run8.bind (run row17503Orientation.signs 7 0x321032a921a99276a25172512130))).map Grid.toRows)
private def box17503_9_gram884_run16 : Option (Grid 11) := box17503_9_gram884_run16Rows.map Grid.ofRows
private theorem box17503_9_gram884_run16_eq : (box17503_9_gram884_run8.bind (run row17503Orientation.signs 7 0x321032a921a99276a25172512130)) = box17503_9_gram884_run16 := by decide +kernel

private theorem box17503_9_gram884_run : box17503_9_gram882_right.bind (run row17503Orientation.signs 23 0x321032a921a99276a251725121305198329597a175a192a19381a25195a853a891a851a891a4718387a1a381a941) = box17503_9_gram884_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x321032a921a99276a251725121305198329597a175a192a19381a25195a853a891a851a891a4718387a1a381a941 box17503_9_gram884_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x321032a921a99276a251725121305198329597a175a192a19381a25195a8 box17503_9_gram884_run8_eq (box17503_9_gram884_run16_eq))

def box17503_9_gram884 : Tree 11 := .close 23 0x321032a921a99276a251725121305198329597a175a192a19381a25195a853a891a851a891a4718387a1a381a941
private theorem box17503_9_gram884_checked : box17503_9_gram884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram882_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram884_run (by decide +kernel)

def box17503_9_gram882 : Tree 11 := .split 3 0x519891a851a8 1 10 (129358459992259) box17503_9_gram883 box17503_9_gram884
private theorem box17503_9_gram882_checked : box17503_9_gram882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram880_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram882_run box17503_9_gram882_left_eq box17503_9_gram882_right_eq box17503_9_gram883_checked box17503_9_gram884_checked

def box17503_9_gram880 : Tree 11 := .split 13 0x5198954354a19381438153a891a851a8718387a184a1a3818031 8 10 (-104210123774790) box17503_9_gram881 box17503_9_gram882
private theorem box17503_9_gram880_checked : box17503_9_gram880.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram876_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram880_run box17503_9_gram880_left_eq box17503_9_gram880_right_eq box17503_9_gram881_checked box17503_9_gram882_checked

def box17503_9_gram876 : Tree 11 := .split 5 0x90319381a94175a891a8 1 8 (161932018082701) box17503_9_gram877 box17503_9_gram880
private theorem box17503_9_gram876_checked : box17503_9_gram876.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram870_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram876_run box17503_9_gram876_left_eq box17503_9_gram876_right_eq box17503_9_gram877_checked box17503_9_gram880_checked

def box17503_9_gram870 : Tree 11 := .split 0 0x0 8 10 (-110497207829158) box17503_9_gram871 box17503_9_gram876
private theorem box17503_9_gram870_checked : box17503_9_gram870.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram869_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram870_run box17503_9_gram870_left_eq box17503_9_gram870_right_eq box17503_9_gram871_checked box17503_9_gram876_checked

private def box17503_9_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram869_right.bind (run row17503Orientation.signs 8 0x5043954354a151989381438153a891a891a451a484a140a1a381a081))).map Grid.toRows)
private def box17503_9_gram885_run0 : Option (Grid 11) := box17503_9_gram885_run0Rows.map Grid.ofRows
private theorem box17503_9_gram885_run0_eq : (box17503_9_gram869_right.bind (run row17503Orientation.signs 8 0x5043954354a151989381438153a891a891a451a484a140a1a381a081)) = box17503_9_gram885_run0 := by decide +kernel

private def box17503_9_gram885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram885_run0.bind (run row17503Orientation.signs 6 0x5043954354a1519893814381))).map Grid.toRows)
private def box17503_9_gram885_run8 : Option (Grid 11) := box17503_9_gram885_run8Rows.map Grid.ofRows
private theorem box17503_9_gram885_run8_eq : (box17503_9_gram885_run0.bind (run row17503Orientation.signs 6 0x5043954354a1519893814381)) = box17503_9_gram885_run8 := by decide +kernel

private theorem box17503_9_gram885_run : box17503_9_gram869_right.bind (run row17503Orientation.signs 14 0x5043954354a151989381438153a891a891a451a484a140a1a381a081) = box17503_9_gram885_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x5043954354a151989381438153a891a891a451a484a140a1a381a081 box17503_9_gram885_run0_eq (box17503_9_gram885_run8_eq)

private def box17503_9_gram885_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram885_run8 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram885_left : Option (Grid 11) := box17503_9_gram885_leftRows.map Grid.ofRows
private theorem box17503_9_gram885_left_eq : splitChild? row17503Orientation.signs box17503_9_gram885_run8 0 0 8 10 (-110497207829158) false = box17503_9_gram885_left := by decide +kernel

private def box17503_9_gram885_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram885_run8 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram885_right : Option (Grid 11) := box17503_9_gram885_rightRows.map Grid.ofRows
private theorem box17503_9_gram885_right_eq : splitChild? row17503Orientation.signs box17503_9_gram885_run8 0 0 8 10 (-110497207829158) true = box17503_9_gram885_right := by decide +kernel

private def box17503_9_gram886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram885_left.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a94175a891a850a886a7718387a184a1a081))).map Grid.toRows)
private def box17503_9_gram886_run0 : Option (Grid 11) := box17503_9_gram886_run0Rows.map Grid.ofRows
private theorem box17503_9_gram886_run0_eq : (box17503_9_gram885_left.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a94175a891a850a886a7718387a184a1a081)) = box17503_9_gram886_run0 := by decide +kernel

private def box17503_9_gram886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram886_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a941))).map Grid.toRows)
private def box17503_9_gram886_run8 : Option (Grid 11) := box17503_9_gram886_run8Rows.map Grid.ofRows
private theorem box17503_9_gram886_run8_eq : (box17503_9_gram886_run0.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a941)) = box17503_9_gram886_run8 := by decide +kernel

private def box17503_9_gram886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram886_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251))).map Grid.toRows)
private def box17503_9_gram886_run16 : Option (Grid 11) := box17503_9_gram886_run16Rows.map Grid.ofRows
private theorem box17503_9_gram886_run16_eq : (box17503_9_gram886_run8.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251)) = box17503_9_gram886_run16 := by decide +kernel

private def box17503_9_gram886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram886_run16.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194))).map Grid.toRows)
private def box17503_9_gram886_run24 : Option (Grid 11) := box17503_9_gram886_run24Rows.map Grid.ofRows
private theorem box17503_9_gram886_run24_eq : (box17503_9_gram886_run16.bind (run row17503Orientation.signs 8 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194)) = box17503_9_gram886_run24 := by decide +kernel

private def box17503_9_gram886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram886_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906120509890626052657164806120))).map Grid.toRows)
private def box17503_9_gram886_run32 : Option (Grid 11) := box17503_9_gram886_run32Rows.map Grid.ofRows
private theorem box17503_9_gram886_run32_eq : (box17503_9_gram886_run24.bind (run row17503Orientation.signs 8 0x863086106310619460846052657186906120509890626052657164806120)) = box17503_9_gram886_run32 := by decide +kernel

private def box17503_9_gram886_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram886_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571))).map Grid.toRows)
private def box17503_9_gram886_run40 : Option (Grid 11) := box17503_9_gram886_run40Rows.map Grid.ofRows
private theorem box17503_9_gram886_run40_eq : (box17503_9_gram886_run32.bind (run row17503Orientation.signs 7 0x8630861063106194608460526571)) = box17503_9_gram886_run40 := by decide +kernel

private theorem box17503_9_gram886_run : box17503_9_gram885_left.bind (run row17503Orientation.signs 47 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a94175a891a850a886a7718387a184a1a081) = box17503_9_gram886_run40 :=
  run_from_eq row17503Orientation.signs 8 39 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a94175a891a850a886a7718387a184a1a081 box17503_9_gram886_run0_eq (run_from_eq row17503Orientation.signs 8 31 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a941 box17503_9_gram886_run8_eq (run_from_eq row17503Orientation.signs 8 23 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251 box17503_9_gram886_run16_eq (run_from_eq row17503Orientation.signs 8 15 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194 box17503_9_gram886_run24_eq (run_from_eq row17503Orientation.signs 8 7 0x863086106310619460846052657186906120509890626052657164806120 box17503_9_gram886_run32_eq (box17503_9_gram886_run40_eq)))))

def box17503_9_gram886 : Tree 11 := .close 47 0x86308610631061946084605265718690612050989062605265716480612061946084605286716571648061206194605264806598605275a192a18671a251659851986194903164a961a995a8a94175a891a850a886a7718387a184a1a081
private theorem box17503_9_gram886_checked : box17503_9_gram886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram885_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram886_run (by decide +kernel)

private def box17503_9_gram887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram885_right.bind (run row17503Orientation.signs 5 0x619464a995a8a94191a8))).map Grid.toRows)
private def box17503_9_gram887_run0 : Option (Grid 11) := box17503_9_gram887_run0Rows.map Grid.ofRows
private theorem box17503_9_gram887_run0_eq : (box17503_9_gram885_right.bind (run row17503Orientation.signs 5 0x619464a995a8a94191a8)) = box17503_9_gram887_run0 := by decide +kernel

private theorem box17503_9_gram887_run : box17503_9_gram885_right.bind (run row17503Orientation.signs 5 0x619464a995a8a94191a8) = box17503_9_gram887_run0 :=
  box17503_9_gram887_run0_eq

private def box17503_9_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram887_run0 0 0 1 8 (161932018082701) false).map Grid.toRows)
private def box17503_9_gram887_left : Option (Grid 11) := box17503_9_gram887_leftRows.map Grid.ofRows
private theorem box17503_9_gram887_left_eq : splitChild? row17503Orientation.signs box17503_9_gram887_run0 0 0 1 8 (161932018082701) false = box17503_9_gram887_left := by decide +kernel

private def box17503_9_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram887_run0 0 0 1 8 (161932018082701) true).map Grid.toRows)
private def box17503_9_gram887_right : Option (Grid 11) := box17503_9_gram887_rightRows.map Grid.ofRows
private theorem box17503_9_gram887_right_eq : splitChild? row17503Orientation.signs box17503_9_gram887_run0 0 0 1 8 (161932018082701) true = box17503_9_gram887_right := by decide +kernel

private def box17503_9_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram887_left.bind (run row17503Orientation.signs 8 0x61206052215050a85198718387a1a0818031))).map Grid.toRows)
private def box17503_9_gram888_run0 : Option (Grid 11) := box17503_9_gram888_run0Rows.map Grid.ofRows
private theorem box17503_9_gram888_run0_eq : (box17503_9_gram887_left.bind (run row17503Orientation.signs 8 0x61206052215050a85198718387a1a0818031)) = box17503_9_gram888_run0 := by decide +kernel

private def box17503_9_gram888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram888_run0.bind (run row17503Orientation.signs 1 0x6120))).map Grid.toRows)
private def box17503_9_gram888_run8 : Option (Grid 11) := box17503_9_gram888_run8Rows.map Grid.ofRows
private theorem box17503_9_gram888_run8_eq : (box17503_9_gram888_run0.bind (run row17503Orientation.signs 1 0x6120)) = box17503_9_gram888_run8 := by decide +kernel

private theorem box17503_9_gram888_run : box17503_9_gram887_left.bind (run row17503Orientation.signs 9 0x61206052215050a85198718387a1a0818031) = box17503_9_gram888_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x61206052215050a85198718387a1a0818031 box17503_9_gram888_run0_eq (box17503_9_gram888_run8_eq)

private def box17503_9_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram888_run8 0 0 1 10 (141932628100995) false).map Grid.toRows)
private def box17503_9_gram888_left : Option (Grid 11) := box17503_9_gram888_leftRows.map Grid.ofRows
private theorem box17503_9_gram888_left_eq : splitChild? row17503Orientation.signs box17503_9_gram888_run8 0 0 1 10 (141932628100995) false = box17503_9_gram888_left := by decide +kernel

private def box17503_9_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram888_run8 0 0 1 10 (141932628100995) true).map Grid.toRows)
private def box17503_9_gram888_right : Option (Grid 11) := box17503_9_gram888_rightRows.map Grid.ofRows
private theorem box17503_9_gram888_right_eq : splitChild? row17503Orientation.signs box17503_9_gram888_run8 0 0 1 10 (141932628100995) true = box17503_9_gram888_right := by decide +kernel

private def box17503_9_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram888_left.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a03164a953a851a875a184a154a1a381a941))).map Grid.toRows)
private def box17503_9_gram889_run0 : Option (Grid 11) := box17503_9_gram889_run0Rows.map Grid.ofRows
private theorem box17503_9_gram889_run0_eq : (box17503_9_gram888_left.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a03164a953a851a875a184a154a1a381a941)) = box17503_9_gram889_run0 := by decide +kernel

private def box17503_9_gram889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram889_run0.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a031))).map Grid.toRows)
private def box17503_9_gram889_run8 : Option (Grid 11) := box17503_9_gram889_run8Rows.map Grid.ofRows
private theorem box17503_9_gram889_run8_eq : (box17503_9_gram889_run0.bind (run row17503Orientation.signs 8 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a031)) = box17503_9_gram889_run8 := by decide +kernel

private def box17503_9_gram889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram889_run8.bind (run row17503Orientation.signs 8 0xa2102176619461526571a25172516480215061206194))).map Grid.toRows)
private def box17503_9_gram889_run16 : Option (Grid 11) := box17503_9_gram889_run16Rows.map Grid.ofRows
private theorem box17503_9_gram889_run16_eq : (box17503_9_gram889_run8.bind (run row17503Orientation.signs 8 0xa2102176619461526571a25172516480215061206194)) = box17503_9_gram889_run16 := by decide +kernel

private def box17503_9_gram889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram889_run16.bind (run row17503Orientation.signs 3 0xa21021766194))).map Grid.toRows)
private def box17503_9_gram889_run24 : Option (Grid 11) := box17503_9_gram889_run24Rows.map Grid.ofRows
private theorem box17503_9_gram889_run24_eq : (box17503_9_gram889_run16.bind (run row17503Orientation.signs 3 0xa21021766194)) = box17503_9_gram889_run24 := by decide +kernel

private theorem box17503_9_gram889_run : box17503_9_gram888_left.bind (run row17503Orientation.signs 27 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a03164a953a851a875a184a154a1a381a941) = box17503_9_gram889_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a03164a953a851a875a184a154a1a381a941 box17503_9_gram889_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a031 box17503_9_gram889_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa2102176619461526571a25172516480215061206194 box17503_9_gram889_run16_eq (box17503_9_gram889_run24_eq)))

def box17503_9_gram889 : Tree 11 := .close 27 0xa2102176619461526571a251725164802150612061945043605240a14381a08186716571a03164a953a851a875a184a154a1a381a941
private theorem box17503_9_gram889_checked : box17503_9_gram889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram888_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram889_run (by decide +kernel)

private def box17503_9_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram888_right.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a94195a853a891a891a4718387a1a381a941))).map Grid.toRows)
private def box17503_9_gram890_run0 : Option (Grid 11) := box17503_9_gram890_run0Rows.map Grid.ofRows
private theorem box17503_9_gram890_run0_eq : (box17503_9_gram888_right.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a94195a853a891a891a4718387a1a381a941)) = box17503_9_gram890_run0 := by decide +kernel

private def box17503_9_gram890_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram890_run0.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a941))).map Grid.toRows)
private def box17503_9_gram890_run8 : Option (Grid 11) := box17503_9_gram890_run8Rows.map Grid.ofRows
private theorem box17503_9_gram890_run8_eq : (box17503_9_gram890_run0.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a941)) = box17503_9_gram890_run8 := by decide +kernel

private def box17503_9_gram890_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram890_run8.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a95198))).map Grid.toRows)
private def box17503_9_gram890_run16 : Option (Grid 11) := box17503_9_gram890_run16Rows.map Grid.ofRows
private theorem box17503_9_gram890_run16_eq : (box17503_9_gram890_run8.bind (run row17503Orientation.signs 8 0x321032a992762176619461526571a2517251213064a95198)) = box17503_9_gram890_run16 := by decide +kernel

private def box17503_9_gram890_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram890_run16.bind (run row17503Orientation.signs 4 0x321032a992762176))).map Grid.toRows)
private def box17503_9_gram890_run24 : Option (Grid 11) := box17503_9_gram890_run24Rows.map Grid.ofRows
private theorem box17503_9_gram890_run24_eq : (box17503_9_gram890_run16.bind (run row17503Orientation.signs 4 0x321032a992762176)) = box17503_9_gram890_run24 := by decide +kernel

private theorem box17503_9_gram890_run : box17503_9_gram888_right.bind (run row17503Orientation.signs 28 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a94195a853a891a891a4718387a1a381a941) = box17503_9_gram890_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a94195a853a891a891a4718387a1a381a941 box17503_9_gram890_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a941 box17503_9_gram890_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x321032a992762176619461526571a2517251213064a95198 box17503_9_gram890_run16_eq (box17503_9_gram890_run24_eq)))

def box17503_9_gram890 : Tree 11 := .close 28 0x321032a992762176619461526571a2517251213064a951983295619497a175a192a19381a251a94195a853a891a891a4718387a1a381a941
private theorem box17503_9_gram890_checked : box17503_9_gram890.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram888_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram890_run (by decide +kernel)

def box17503_9_gram888 : Tree 11 := .split 9 0x61206052215050a85198718387a1a0818031 1 10 (141932628100995) box17503_9_gram889 box17503_9_gram890
private theorem box17503_9_gram888_checked : box17503_9_gram888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram887_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram888_run box17503_9_gram888_left_eq box17503_9_gram888_right_eq box17503_9_gram889_checked box17503_9_gram890_checked

private def box17503_9_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram887_right.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a853a891a851a85198718387a1a981a381))).map Grid.toRows)
private def box17503_9_gram891_run0 : Option (Grid 11) := box17503_9_gram891_run0Rows.map Grid.ofRows
private theorem box17503_9_gram891_run0_eq : (box17503_9_gram887_right.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a853a891a851a85198718387a1a981a381)) = box17503_9_gram891_run0 := by decide +kernel

private def box17503_9_gram891_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram891_run0.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a8))).map Grid.toRows)
private def box17503_9_gram891_run8 : Option (Grid 11) := box17503_9_gram891_run8Rows.map Grid.ofRows
private theorem box17503_9_gram891_run8_eq : (box17503_9_gram891_run0.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a8)) = box17503_9_gram891_run8 := by decide +kernel

private def box17503_9_gram891_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram891_run8.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a9))).map Grid.toRows)
private def box17503_9_gram891_run16 : Option (Grid 11) := box17503_9_gram891_run16Rows.map Grid.ofRows
private theorem box17503_9_gram891_run16_eq : (box17503_9_gram891_run8.bind (run row17503Orientation.signs 8 0x716261527261725121306120321032956194605275a192a15031213064a9)) = box17503_9_gram891_run16 := by decide +kernel

private def box17503_9_gram891_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram891_run16.bind (run row17503Orientation.signs 7 0x7162615272617251213061203210))).map Grid.toRows)
private def box17503_9_gram891_run24 : Option (Grid 11) := box17503_9_gram891_run24Rows.map Grid.ofRows
private theorem box17503_9_gram891_run24_eq : (box17503_9_gram891_run16.bind (run row17503Orientation.signs 7 0x7162615272617251213061203210)) = box17503_9_gram891_run24 := by decide +kernel

private theorem box17503_9_gram891_run : box17503_9_gram887_right.bind (run row17503Orientation.signs 31 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a853a891a851a85198718387a1a981a381) = box17503_9_gram891_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a853a891a851a85198718387a1a981a381 box17503_9_gram891_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a8 box17503_9_gram891_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x716261527261725121306120321032956194605275a192a15031213064a9 box17503_9_gram891_run16_eq (box17503_9_gram891_run24_eq)))

def box17503_9_gram891 : Tree 11 := .close 31 0x716261527261725121306120321032956194605275a192a15031213064a995a85198329592a39381a251a94195a853a891a851a85198718387a1a981a381
private theorem box17503_9_gram891_checked : box17503_9_gram891.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram887_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram891_run (by decide +kernel)

def box17503_9_gram887 : Tree 11 := .split 5 0x619464a995a8a94191a8 1 8 (161932018082701) box17503_9_gram888 box17503_9_gram891
private theorem box17503_9_gram887_checked : box17503_9_gram887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram885_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram887_run box17503_9_gram887_left_eq box17503_9_gram887_right_eq box17503_9_gram888_checked box17503_9_gram891_checked

def box17503_9_gram885 : Tree 11 := .split 14 0x5043954354a151989381438153a891a891a451a484a140a1a381a081 8 10 (-110497207829158) box17503_9_gram886 box17503_9_gram887
private theorem box17503_9_gram885_checked : box17503_9_gram885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram869_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram885_run box17503_9_gram885_left_eq box17503_9_gram885_right_eq box17503_9_gram886_checked box17503_9_gram887_checked

def box17503_9_gram869 : Tree 11 := .split 1 0x8031 1 10 (135645544046627) box17503_9_gram870 box17503_9_gram885
private theorem box17503_9_gram869_checked : box17503_9_gram869.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram868_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram869_run box17503_9_gram869_left_eq box17503_9_gram869_right_eq box17503_9_gram870_checked box17503_9_gram885_checked

private def box17503_9_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram868_right.bind (run row17503Orientation.signs 8 0x519895a39381a31053a891a8a981a381a081))).map Grid.toRows)
private def box17503_9_gram892_run0 : Option (Grid 11) := box17503_9_gram892_run0Rows.map Grid.ofRows
private theorem box17503_9_gram892_run0_eq : (box17503_9_gram868_right.bind (run row17503Orientation.signs 8 0x519895a39381a31053a891a8a981a381a081)) = box17503_9_gram892_run0 := by decide +kernel

private def box17503_9_gram892_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram892_run0.bind (run row17503Orientation.signs 1 0x5198))).map Grid.toRows)
private def box17503_9_gram892_run8 : Option (Grid 11) := box17503_9_gram892_run8Rows.map Grid.ofRows
private theorem box17503_9_gram892_run8_eq : (box17503_9_gram892_run0.bind (run row17503Orientation.signs 1 0x5198)) = box17503_9_gram892_run8 := by decide +kernel

private theorem box17503_9_gram892_run : box17503_9_gram868_right.bind (run row17503Orientation.signs 9 0x519895a39381a31053a891a8a981a381a081) = box17503_9_gram892_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x519895a39381a31053a891a8a981a381a081 box17503_9_gram892_run0_eq (box17503_9_gram892_run8_eq)

private def box17503_9_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram892_run8 0 0 1 10 (135645544046627) false).map Grid.toRows)
private def box17503_9_gram892_left : Option (Grid 11) := box17503_9_gram892_leftRows.map Grid.ofRows
private theorem box17503_9_gram892_left_eq : splitChild? row17503Orientation.signs box17503_9_gram892_run8 0 0 1 10 (135645544046627) false = box17503_9_gram892_left := by decide +kernel

private def box17503_9_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram892_run8 0 0 1 10 (135645544046627) true).map Grid.toRows)
private def box17503_9_gram892_right : Option (Grid 11) := box17503_9_gram892_rightRows.map Grid.ofRows
private theorem box17503_9_gram892_right_eq : splitChild? row17503Orientation.signs box17503_9_gram892_run8 0 0 1 10 (135645544046627) true = box17503_9_gram892_right := by decide +kernel

private def box17503_9_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram892_left.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_9_gram893_run0 : Option (Grid 11) := box17503_9_gram893_run0Rows.map Grid.ofRows
private theorem box17503_9_gram893_run0_eq : (box17503_9_gram892_left.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_9_gram893_run0 := by decide +kernel

private theorem box17503_9_gram893_run : box17503_9_gram892_left.bind (run row17503Orientation.signs 1 0x87a1) = box17503_9_gram893_run0 :=
  box17503_9_gram893_run0_eq

private def box17503_9_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram893_run0 0 0 8 10 (-110497207829158) false).map Grid.toRows)
private def box17503_9_gram893_left : Option (Grid 11) := box17503_9_gram893_leftRows.map Grid.ofRows
private theorem box17503_9_gram893_left_eq : splitChild? row17503Orientation.signs box17503_9_gram893_run0 0 0 8 10 (-110497207829158) false = box17503_9_gram893_left := by decide +kernel

private def box17503_9_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram893_run0 0 0 8 10 (-110497207829158) true).map Grid.toRows)
private def box17503_9_gram893_right : Option (Grid 11) := box17503_9_gram893_rightRows.map Grid.ofRows
private theorem box17503_9_gram893_right_eq : splitChild? row17503Orientation.signs box17503_9_gram893_run0 0 0 8 10 (-110497207829158) true = box17503_9_gram893_right := by decide +kernel

private def box17503_9_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram893_left.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a882a5a251a94121a0a310a21091a851a8a081))).map Grid.toRows)
private def box17503_9_gram894_run0 : Option (Grid 11) := box17503_9_gram894_run0Rows.map Grid.ofRows
private theorem box17503_9_gram894_run0_eq : (box17503_9_gram893_left.bind (run row17503Orientation.signs 8 0xa291a25192312130321032a882a5a251a94121a0a310a21091a851a8a081)) = box17503_9_gram894_run0 := by decide +kernel

private def box17503_9_gram894_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram894_run0.bind (run row17503Orientation.signs 7 0xa291a25192312130321032a882a5))).map Grid.toRows)
private def box17503_9_gram894_run8 : Option (Grid 11) := box17503_9_gram894_run8Rows.map Grid.ofRows
private theorem box17503_9_gram894_run8_eq : (box17503_9_gram894_run0.bind (run row17503Orientation.signs 7 0xa291a25192312130321032a882a5)) = box17503_9_gram894_run8 := by decide +kernel

private theorem box17503_9_gram894_run : box17503_9_gram893_left.bind (run row17503Orientation.signs 15 0xa291a25192312130321032a882a5a251a94121a0a310a21091a851a8a081) = box17503_9_gram894_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa291a25192312130321032a882a5a251a94121a0a310a21091a851a8a081 box17503_9_gram894_run0_eq (box17503_9_gram894_run8_eq)

def box17503_9_gram894 : Tree 11 := .close 15 0xa291a25192312130321032a882a5a251a94121a0a310a21091a851a8a081
private theorem box17503_9_gram894_checked : box17503_9_gram894.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram893_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram894_run (by decide +kernel)

private def box17503_9_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram893_right.bind (run row17503Orientation.signs 8 0x6052659850438671403143515198619454a164a995a8a94153a891a8))).map Grid.toRows)
private def box17503_9_gram895_run0 : Option (Grid 11) := box17503_9_gram895_run0Rows.map Grid.ofRows
private theorem box17503_9_gram895_run0_eq : (box17503_9_gram893_right.bind (run row17503Orientation.signs 8 0x6052659850438671403143515198619454a164a995a8a94153a891a8)) = box17503_9_gram895_run0 := by decide +kernel

private def box17503_9_gram895_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram895_run0.bind (run row17503Orientation.signs 6 0x605265985043867140314351))).map Grid.toRows)
private def box17503_9_gram895_run8 : Option (Grid 11) := box17503_9_gram895_run8Rows.map Grid.ofRows
private theorem box17503_9_gram895_run8_eq : (box17503_9_gram895_run0.bind (run row17503Orientation.signs 6 0x605265985043867140314351)) = box17503_9_gram895_run8 := by decide +kernel

private theorem box17503_9_gram895_run : box17503_9_gram893_right.bind (run row17503Orientation.signs 14 0x6052659850438671403143515198619454a164a995a8a94153a891a8) = box17503_9_gram895_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x6052659850438671403143515198619454a164a995a8a94153a891a8 box17503_9_gram895_run0_eq (box17503_9_gram895_run8_eq)

private def box17503_9_gram895_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram895_run8 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram895_left : Option (Grid 11) := box17503_9_gram895_leftRows.map Grid.ofRows
private theorem box17503_9_gram895_left_eq : splitChild? row17503Orientation.signs box17503_9_gram895_run8 0 0 1 8 (186321595754437) false = box17503_9_gram895_left := by decide +kernel

private def box17503_9_gram895_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram895_run8 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram895_right : Option (Grid 11) := box17503_9_gram895_rightRows.map Grid.ofRows
private theorem box17503_9_gram895_right_eq : splitChild? row17503Orientation.signs box17503_9_gram895_run8 0 0 1 8 (186321595754437) true = box17503_9_gram895_right := by decide +kernel

private def box17503_9_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram895_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a850a85198718384a1a3819381a0818031))).map Grid.toRows)
private def box17503_9_gram896_run0 : Option (Grid 11) := box17503_9_gram896_run0Rows.map Grid.ofRows
private theorem box17503_9_gram896_run0_eq : (box17503_9_gram895_left.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a850a85198718384a1a3819381a0818031)) = box17503_9_gram896_run0 := by decide +kernel

private def box17503_9_gram896_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram896_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a8))).map Grid.toRows)
private def box17503_9_gram896_run8 : Option (Grid 11) := box17503_9_gram896_run8Rows.map Grid.ofRows
private theorem box17503_9_gram896_run8_eq : (box17503_9_gram896_run0.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a8)) = box17503_9_gram896_run8 := by decide +kernel

private def box17503_9_gram896_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram896_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295))).map Grid.toRows)
private def box17503_9_gram896_run16 : Option (Grid 11) := box17503_9_gram896_run16Rows.map Grid.ofRows
private theorem box17503_9_gram896_run16_eq : (box17503_9_gram896_run8.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295)) = box17503_9_gram896_run16 := by decide +kernel

private def box17503_9_gram896_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram896_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571))).map Grid.toRows)
private def box17503_9_gram896_run24 : Option (Grid 11) := box17503_9_gram896_run24Rows.map Grid.ofRows
private theorem box17503_9_gram896_run24_eq : (box17503_9_gram896_run16.bind (run row17503Orientation.signs 8 0x312032a821768295a2856194615292a16571)) = box17503_9_gram896_run24 := by decide +kernel

private def box17503_9_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram896_run24.bind (run row17503Orientation.signs 1 0x3120))).map Grid.toRows)
private def box17503_9_gram896_run32 : Option (Grid 11) := box17503_9_gram896_run32Rows.map Grid.ofRows
private theorem box17503_9_gram896_run32_eq : (box17503_9_gram896_run24.bind (run row17503Orientation.signs 1 0x3120)) = box17503_9_gram896_run32 := by decide +kernel

private theorem box17503_9_gram896_run : box17503_9_gram895_left.bind (run row17503Orientation.signs 33 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a850a85198718384a1a3819381a0818031) = box17503_9_gram896_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a850a85198718384a1a3819381a0818031 box17503_9_gram896_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a8 box17503_9_gram896_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295 box17503_9_gram896_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x312032a821768295a2856194615292a16571 box17503_9_gram896_run24_eq (box17503_9_gram896_run32_eq))))

def box17503_9_gram896 : Tree 11 := .close 33 0x312032a821768295a2856194615292a16571a2517251648021306120321082953295605275a192a18671a2515031215053a850a85198718384a1a3819381a0818031
private theorem box17503_9_gram896_checked : box17503_9_gram896.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram895_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram896_run (by decide +kernel)

private def box17503_9_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram895_right.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a186a184a170a140a1a381a08184318031))).map Grid.toRows)
private def box17503_9_gram897_run0 : Option (Grid 11) := box17503_9_gram897_run0Rows.map Grid.ofRows
private theorem box17503_9_gram897_run0_eq : (box17503_9_gram895_right.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a186a184a170a140a1a381a08184318031)) = box17503_9_gram897_run0 := by decide +kernel

private def box17503_9_gram897_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram897_run0.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a1))).map Grid.toRows)
private def box17503_9_gram897_run8 : Option (Grid 11) := box17503_9_gram897_run8Rows.map Grid.ofRows
private theorem box17503_9_gram897_run8_eq : (box17503_9_gram897_run0.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a1)) = box17503_9_gram897_run8 := by decide +kernel

private def box17503_9_gram897_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram897_run8.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a8))).map Grid.toRows)
private def box17503_9_gram897_run16 : Option (Grid 11) := box17503_9_gram897_run16Rows.map Grid.ofRows
private theorem box17503_9_gram897_run16_eq : (box17503_9_gram897_run8.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a8)) = box17503_9_gram897_run16 := by decide +kernel

private def box17503_9_gram897_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram897_run16.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a193819081657160719031))).map Grid.toRows)
private def box17503_9_gram897_run24 : Option (Grid 11) := box17503_9_gram897_run24Rows.map Grid.ofRows
private theorem box17503_9_gram897_run24_eq : (box17503_9_gram897_run16.bind (run row17503Orientation.signs 8 0x2096928682a58694609440939062605292a193819081657160719031)) = box17503_9_gram897_run24 := by decide +kernel

private def box17503_9_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram897_run24.bind (run row17503Orientation.signs 6 0x2096928682a5869460944093))).map Grid.toRows)
private def box17503_9_gram897_run32 : Option (Grid 11) := box17503_9_gram897_run32Rows.map Grid.ofRows
private theorem box17503_9_gram897_run32_eq : (box17503_9_gram897_run24.bind (run row17503Orientation.signs 6 0x2096928682a5869460944093)) = box17503_9_gram897_run32 := by decide +kernel

private theorem box17503_9_gram897_run : box17503_9_gram895_right.bind (run row17503Orientation.signs 38 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a186a184a170a140a1a381a08184318031) = box17503_9_gram897_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a186a184a170a140a1a381a08184318031 box17503_9_gram897_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a1 box17503_9_gram897_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a8 box17503_9_gram897_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x2096928682a58694609440939062605292a193819081657160719031 box17503_9_gram897_run24_eq (box17503_9_gram897_run32_eq))))

def box17503_9_gram897 : Tree 11 := .close 38 0x2096928682a58694609440939062605292a1938190816571607190315031502121a06480a21075a853a891a861a851a886a7619491846084708387a186a184a170a140a1a381a08184318031
private theorem box17503_9_gram897_checked : box17503_9_gram897.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram895_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram897_run (by decide +kernel)

def box17503_9_gram895 : Tree 11 := .split 14 0x6052659850438671403143515198619454a164a995a8a94153a891a8 1 8 (186321595754437) box17503_9_gram896 box17503_9_gram897
private theorem box17503_9_gram895_checked : box17503_9_gram895.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram893_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram895_run box17503_9_gram895_left_eq box17503_9_gram895_right_eq box17503_9_gram896_checked box17503_9_gram897_checked

def box17503_9_gram893 : Tree 11 := .split 1 0x87a1 8 10 (-110497207829158) box17503_9_gram894 box17503_9_gram895
private theorem box17503_9_gram893_checked : box17503_9_gram893.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram892_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram893_run box17503_9_gram893_left_eq box17503_9_gram893_right_eq box17503_9_gram894_checked box17503_9_gram895_checked

private def box17503_9_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram892_right.bind (run row17503Orientation.signs 8 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0a310a21064a991a891a451a4a081a941))).map Grid.toRows)
private def box17503_9_gram898_run0 : Option (Grid 11) := box17503_9_gram898_run0Rows.map Grid.ofRows
private theorem box17503_9_gram898_run0_eq : (box17503_9_gram892_right.bind (run row17503Orientation.signs 8 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0a310a21064a991a891a451a4a081a941)) = box17503_9_gram898_run0 := by decide +kernel

private def box17503_9_gram898_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram898_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0))).map Grid.toRows)
private def box17503_9_gram898_run8 : Option (Grid 11) := box17503_9_gram898_run8Rows.map Grid.ofRows
private theorem box17503_9_gram898_run8_eq : (box17503_9_gram898_run0.bind (run row17503Orientation.signs 8 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0)) = box17503_9_gram898_run8 := by decide +kernel

private def box17503_9_gram898_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram898_run8.bind (run row17503Orientation.signs 6 0xa291a2717261a25192312130))).map Grid.toRows)
private def box17503_9_gram898_run16 : Option (Grid 11) := box17503_9_gram898_run16Rows.map Grid.ofRows
private theorem box17503_9_gram898_run16_eq : (box17503_9_gram898_run8.bind (run row17503Orientation.signs 6 0xa291a2717261a25192312130)) = box17503_9_gram898_run16 := by decide +kernel

private theorem box17503_9_gram898_run : box17503_9_gram892_right.bind (run row17503Orientation.signs 22 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0a310a21064a991a891a451a4a081a941) = box17503_9_gram898_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0a310a21064a991a891a451a4a081a941 box17503_9_gram898_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0 box17503_9_gram898_run8_eq (box17503_9_gram898_run16_eq))

def box17503_9_gram898 : Tree 11 := .close 22 0xa291a2717261a25192312130321061a932a882a56194a251a94121a0a310a21064a991a891a451a4a081a941
private theorem box17503_9_gram898_checked : box17503_9_gram898.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram892_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram898_run (by decide +kernel)

def box17503_9_gram892 : Tree 11 := .split 9 0x519895a39381a31053a891a8a981a381a081 1 10 (135645544046627) box17503_9_gram893 box17503_9_gram898
private theorem box17503_9_gram892_checked : box17503_9_gram892.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram868_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram892_run box17503_9_gram892_left_eq box17503_9_gram892_right_eq box17503_9_gram893_checked box17503_9_gram898_checked

def box17503_9_gram868 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram869 box17503_9_gram892
private theorem box17503_9_gram868_checked : box17503_9_gram868.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram862_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram868_run box17503_9_gram868_left_eq box17503_9_gram868_right_eq box17503_9_gram869_checked box17503_9_gram892_checked

def box17503_9_gram862 : Tree 11 := .split 2 0x91a451a4 8 10 (-123071375937893) box17503_9_gram863 box17503_9_gram868
theorem box17503_9_gram862_checked : box17503_9_gram862.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram776_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram862_run box17503_9_gram862_left_eq box17503_9_gram862_right_eq box17503_9_gram863_checked box17503_9_gram868_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
