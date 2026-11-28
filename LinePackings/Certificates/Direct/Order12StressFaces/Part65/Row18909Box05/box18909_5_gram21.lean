module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box05.Bounds

/-! # Gram checks for row 18909 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_5_gram21_run : box18909_5_gram20_left.bind (run row18909Orientation.signs 0 0x0) = box18909_5_gram20_left :=
  run_from_zero row18909Orientation.signs 0 box18909_5_gram20_left

private def box18909_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_left 0 0 3 9 (-60775130990273) false).map Grid.toRows)
private def box18909_5_gram21_left : Option (Grid 12) := box18909_5_gram21_leftRows.map Grid.ofRows
private theorem box18909_5_gram21_left_eq : splitChild? row18909Orientation.signs box18909_5_gram20_left 0 0 3 9 (-60775130990273) false = box18909_5_gram21_left := by decide +kernel

private def box18909_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram20_left 0 0 3 9 (-60775130990273) true).map Grid.toRows)
private def box18909_5_gram21_right : Option (Grid 12) := box18909_5_gram21_rightRows.map Grid.ofRows
private theorem box18909_5_gram21_right_eq : splitChild? row18909Orientation.signs box18909_5_gram20_left 0 0 3 9 (-60775130990273) true = box18909_5_gram21_right := by decide +kernel

private def box18909_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram21_left.bind (run row18909Orientation.signs 1 0x6397))).map Grid.toRows)
private def box18909_5_gram22_run0 : Option (Grid 12) := box18909_5_gram22_run0Rows.map Grid.ofRows
private theorem box18909_5_gram22_run0_eq : (box18909_5_gram21_left.bind (run row18909Orientation.signs 1 0x6397)) = box18909_5_gram22_run0 := by decide +kernel

private theorem box18909_5_gram22_run : box18909_5_gram21_left.bind (run row18909Orientation.signs 1 0x6397) = box18909_5_gram22_run0 :=
  box18909_5_gram22_run0_eq

private def box18909_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram22_run0 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram22_left : Option (Grid 12) := box18909_5_gram22_leftRows.map Grid.ofRows
private theorem box18909_5_gram22_left_eq : splitChild? row18909Orientation.signs box18909_5_gram22_run0 0 0 1 9 (50091510373168) false = box18909_5_gram22_left := by decide +kernel

private def box18909_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram22_run0 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram22_right : Option (Grid 12) := box18909_5_gram22_rightRows.map Grid.ofRows
private theorem box18909_5_gram22_right_eq : splitChild? row18909Orientation.signs box18909_5_gram22_run0 0 0 1 9 (50091510373168) true = box18909_5_gram22_right := by decide +kernel

private def box18909_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram22_left.bind (run row18909Orientation.signs 10 0x9253215395324351619492535491539143919031))).map Grid.toRows)
private def box18909_5_gram23_run0 : Option (Grid 12) := box18909_5_gram23_run0Rows.map Grid.ofRows
private theorem box18909_5_gram23_run0_eq : (box18909_5_gram22_left.bind (run row18909Orientation.signs 10 0x9253215395324351619492535491539143919031)) = box18909_5_gram23_run0 := by decide +kernel

private theorem box18909_5_gram23_run : box18909_5_gram22_left.bind (run row18909Orientation.signs 10 0x9253215395324351619492535491539143919031) = box18909_5_gram23_run0 :=
  box18909_5_gram23_run0_eq

private def box18909_5_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram23_run0 0 0 5 9 (-33362590533133) false).map Grid.toRows)
private def box18909_5_gram23_left : Option (Grid 12) := box18909_5_gram23_leftRows.map Grid.ofRows
private theorem box18909_5_gram23_left_eq : splitChild? row18909Orientation.signs box18909_5_gram23_run0 0 0 5 9 (-33362590533133) false = box18909_5_gram23_left := by decide +kernel

private def box18909_5_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram23_run0 0 0 5 9 (-33362590533133) true).map Grid.toRows)
private def box18909_5_gram23_right : Option (Grid 12) := box18909_5_gram23_rightRows.map Grid.ofRows
private theorem box18909_5_gram23_right_eq : splitChild? row18909Orientation.signs box18909_5_gram23_run0 0 0 5 9 (-33362590533133) true = box18909_5_gram23_right := by decide +kernel

private def box18909_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram23_left.bind (run row18909Orientation.signs 32 0x8653854353624362635265325432659142515421432185608540321054964296219664956395619521956453925395626052653265913210219661729532769185302130612032107296769372939253725321536392609243515431503163902130321092532153609254915391))).map Grid.toRows)
private def box18909_5_gram24_run0 : Option (Grid 12) := box18909_5_gram24_run0Rows.map Grid.ofRows
private theorem box18909_5_gram24_run0_eq : (box18909_5_gram23_left.bind (run row18909Orientation.signs 32 0x8653854353624362635265325432659142515421432185608540321054964296219664956395619521956453925395626052653265913210219661729532769185302130612032107296769372939253725321536392609243515431503163902130321092532153609254915391)) = box18909_5_gram24_run0 := by decide +kernel

private def box18909_5_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram24_run0.bind (run row18909Orientation.signs 23 0x86538543536243626352653254326591425154214321856085403210549642962196649563956195219564539253))).map Grid.toRows)
private def box18909_5_gram24_run32 : Option (Grid 12) := box18909_5_gram24_run32Rows.map Grid.ofRows
private theorem box18909_5_gram24_run32_eq : (box18909_5_gram24_run0.bind (run row18909Orientation.signs 23 0x86538543536243626352653254326591425154214321856085403210549642962196649563956195219564539253)) = box18909_5_gram24_run32 := by decide +kernel

private theorem box18909_5_gram24_run : box18909_5_gram23_left.bind (run row18909Orientation.signs 55 0x8653854353624362635265325432659142515421432185608540321054964296219664956395619521956453925395626052653265913210219661729532769185302130612032107296769372939253725321536392609243515431503163902130321092532153609254915391) = box18909_5_gram24_run32 :=
  run_from_eq row18909Orientation.signs 32 23 0x8653854353624362635265325432659142515421432185608540321054964296219664956395619521956453925395626052653265913210219661729532769185302130612032107296769372939253725321536392609243515431503163902130321092532153609254915391 box18909_5_gram24_run0_eq (box18909_5_gram24_run32_eq)

def box18909_5_gram24 : Tree 12 := .close 55 0x8653854353624362635265325432659142515421432185608540321054964296219664956395619521956453925395626052653265913210219661729532769185302130612032107296769372939253725321536392609243515431503163902130321092532153609254915391
private theorem box18909_5_gram24_checked : box18909_5_gram24.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram23_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram24_run (by decide +kernel)

private def box18909_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram23_right.bind (run row18909Orientation.signs 5 0x60929253729121303210))).map Grid.toRows)
private def box18909_5_gram25_run0 : Option (Grid 12) := box18909_5_gram25_run0Rows.map Grid.ofRows
private theorem box18909_5_gram25_run0_eq : (box18909_5_gram23_right.bind (run row18909Orientation.signs 5 0x60929253729121303210)) = box18909_5_gram25_run0 := by decide +kernel

private theorem box18909_5_gram25_run : box18909_5_gram23_right.bind (run row18909Orientation.signs 5 0x60929253729121303210) = box18909_5_gram25_run0 :=
  box18909_5_gram25_run0_eq

private def box18909_5_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram25_run0 0 0 3 9 (-79317839006655) false).map Grid.toRows)
private def box18909_5_gram25_left : Option (Grid 12) := box18909_5_gram25_leftRows.map Grid.ofRows
private theorem box18909_5_gram25_left_eq : splitChild? row18909Orientation.signs box18909_5_gram25_run0 0 0 3 9 (-79317839006655) false = box18909_5_gram25_left := by decide +kernel

private def box18909_5_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram25_run0 0 0 3 9 (-79317839006655) true).map Grid.toRows)
private def box18909_5_gram25_right : Option (Grid 12) := box18909_5_gram25_rightRows.map Grid.ofRows
private theorem box18909_5_gram25_right_eq : splitChild? row18909Orientation.signs box18909_5_gram25_run0 0 0 3 9 (-79317839006655) true = box18909_5_gram25_right := by decide +kernel

private def box18909_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram25_left.bind (run row18909Orientation.signs 32 0x928698b58695b96585949854956385635463926398536453b56263526532823121303210219661726352769185402130321082b6b296729676936593729361939263639285415431503163902130321063977193925321538143539143919031))).map Grid.toRows)
private def box18909_5_gram26_run0 : Option (Grid 12) := box18909_5_gram26_run0Rows.map Grid.ofRows
private theorem box18909_5_gram26_run0_eq : (box18909_5_gram25_left.bind (run row18909Orientation.signs 32 0x928698b58695b96585949854956385635463926398536453b56263526532823121303210219661726352769185402130321082b6b296729676936593729361939263639285415431503163902130321063977193925321538143539143919031)) = box18909_5_gram26_run0 := by decide +kernel

private def box18909_5_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram26_run0.bind (run row18909Orientation.signs 16 0x928698b58695b96585949854956385635463926398536453b562635265328231))).map Grid.toRows)
private def box18909_5_gram26_run32 : Option (Grid 12) := box18909_5_gram26_run32Rows.map Grid.ofRows
private theorem box18909_5_gram26_run32_eq : (box18909_5_gram26_run0.bind (run row18909Orientation.signs 16 0x928698b58695b96585949854956385635463926398536453b562635265328231)) = box18909_5_gram26_run32 := by decide +kernel

private theorem box18909_5_gram26_run : box18909_5_gram25_left.bind (run row18909Orientation.signs 48 0x928698b58695b96585949854956385635463926398536453b56263526532823121303210219661726352769185402130321082b6b296729676936593729361939263639285415431503163902130321063977193925321538143539143919031) = box18909_5_gram26_run32 :=
  run_from_eq row18909Orientation.signs 32 16 0x928698b58695b96585949854956385635463926398536453b56263526532823121303210219661726352769185402130321082b6b296729676936593729361939263639285415431503163902130321063977193925321538143539143919031 box18909_5_gram26_run0_eq (box18909_5_gram26_run32_eq)

def box18909_5_gram26 : Tree 12 := .close 48 0x928698b58695b96585949854956385635463926398536453b56263526532823121303210219661726352769185402130321082b6b296729676936593729361939263639285415431503163902130321063977193925321538143539143919031
private theorem box18909_5_gram26_checked : box18909_5_gram26.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram25_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram26_run (by decide +kernel)

private def box18909_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram25_right.bind (run row18909Orientation.signs 32 0x61846183867381437691432187602130321042962196649563956195649365326032769160312130321021966395619565326591213032102196617276917296879376937293619370939253639290316390))).map Grid.toRows)
private def box18909_5_gram27_run0 : Option (Grid 12) := box18909_5_gram27_run0Rows.map Grid.ofRows
private theorem box18909_5_gram27_run0_eq : (box18909_5_gram25_right.bind (run row18909Orientation.signs 32 0x61846183867381437691432187602130321042962196649563956195649365326032769160312130321021966395619565326591213032102196617276917296879376937293619370939253639290316390)) = box18909_5_gram27_run0 := by decide +kernel

private def box18909_5_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram27_run0.bind (run row18909Orientation.signs 9 0x618461838673814376914321876021303210))).map Grid.toRows)
private def box18909_5_gram27_run32 : Option (Grid 12) := box18909_5_gram27_run32Rows.map Grid.ofRows
private theorem box18909_5_gram27_run32_eq : (box18909_5_gram27_run0.bind (run row18909Orientation.signs 9 0x618461838673814376914321876021303210)) = box18909_5_gram27_run32 := by decide +kernel

private theorem box18909_5_gram27_run : box18909_5_gram25_right.bind (run row18909Orientation.signs 41 0x61846183867381437691432187602130321042962196649563956195649365326032769160312130321021966395619565326591213032102196617276917296879376937293619370939253639290316390) = box18909_5_gram27_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x61846183867381437691432187602130321042962196649563956195649365326032769160312130321021966395619565326591213032102196617276917296879376937293619370939253639290316390 box18909_5_gram27_run0_eq (box18909_5_gram27_run32_eq)

def box18909_5_gram27 : Tree 12 := .close 41 0x61846183867381437691432187602130321042962196649563956195649365326032769160312130321021966395619565326591213032102196617276917296879376937293619370939253639290316390
private theorem box18909_5_gram27_checked : box18909_5_gram27.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram25_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram27_run (by decide +kernel)

def box18909_5_gram25 : Tree 12 := .split 5 0x60929253729121303210 3 9 (-79317839006655) box18909_5_gram26 box18909_5_gram27
private theorem box18909_5_gram25_checked : box18909_5_gram25.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram23_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram25_run box18909_5_gram25_left_eq box18909_5_gram25_right_eq box18909_5_gram26_checked box18909_5_gram27_checked

def box18909_5_gram23 : Tree 12 := .split 10 0x9253215395324351619492535491539143919031 5 9 (-33362590533133) box18909_5_gram24 box18909_5_gram25
private theorem box18909_5_gram23_checked : box18909_5_gram23.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram22_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram23_run box18909_5_gram23_left_eq box18909_5_gram23_right_eq box18909_5_gram24_checked box18909_5_gram25_checked

private def box18909_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram22_right.bind (run row18909Orientation.signs 26 0x50212130321021966194649361939153639253914351503163902130321092539153215390535491539193519051953121303210))).map Grid.toRows)
private def box18909_5_gram28_run0 : Option (Grid 12) := box18909_5_gram28_run0Rows.map Grid.ofRows
private theorem box18909_5_gram28_run0_eq : (box18909_5_gram22_right.bind (run row18909Orientation.signs 26 0x50212130321021966194649361939153639253914351503163902130321092539153215390535491539193519051953121303210)) = box18909_5_gram28_run0 := by decide +kernel

private theorem box18909_5_gram28_run : box18909_5_gram22_right.bind (run row18909Orientation.signs 26 0x50212130321021966194649361939153639253914351503163902130321092539153215390535491539193519051953121303210) = box18909_5_gram28_run0 :=
  box18909_5_gram28_run0_eq

def box18909_5_gram28 : Tree 12 := .close 26 0x50212130321021966194649361939153639253914351503163902130321092539153215390535491539193519051953121303210
private theorem box18909_5_gram28_checked : box18909_5_gram28.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram22_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram28_run (by decide +kernel)

def box18909_5_gram22 : Tree 12 := .split 1 0x6397 1 9 (50091510373168) box18909_5_gram23 box18909_5_gram28
private theorem box18909_5_gram22_checked : box18909_5_gram22.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram22_run box18909_5_gram22_left_eq box18909_5_gram22_right_eq box18909_5_gram23_checked box18909_5_gram28_checked

private def box18909_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram21_right.bind (run row18909Orientation.signs 2 0x92539532))).map Grid.toRows)
private def box18909_5_gram29_run0 : Option (Grid 12) := box18909_5_gram29_run0Rows.map Grid.ofRows
private theorem box18909_5_gram29_run0_eq : (box18909_5_gram21_right.bind (run row18909Orientation.signs 2 0x92539532)) = box18909_5_gram29_run0 := by decide +kernel

private theorem box18909_5_gram29_run : box18909_5_gram21_right.bind (run row18909Orientation.signs 2 0x92539532) = box18909_5_gram29_run0 :=
  box18909_5_gram29_run0_eq

private def box18909_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram29_run0 0 0 1 9 (50091510373168) false).map Grid.toRows)
private def box18909_5_gram29_left : Option (Grid 12) := box18909_5_gram29_leftRows.map Grid.ofRows
private theorem box18909_5_gram29_left_eq : splitChild? row18909Orientation.signs box18909_5_gram29_run0 0 0 1 9 (50091510373168) false = box18909_5_gram29_left := by decide +kernel

private def box18909_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram29_run0 0 0 1 9 (50091510373168) true).map Grid.toRows)
private def box18909_5_gram29_right : Option (Grid 12) := box18909_5_gram29_rightRows.map Grid.ofRows
private theorem box18909_5_gram29_right_eq : splitChild? row18909Orientation.signs box18909_5_gram29_run0 0 0 1 9 (50091510373168) true = box18909_5_gram29_right := by decide +kernel

private def box18909_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram29_left.bind (run row18909Orientation.signs 7 0x7653639263906120619460929031))).map Grid.toRows)
private def box18909_5_gram30_run0 : Option (Grid 12) := box18909_5_gram30_run0Rows.map Grid.ofRows
private theorem box18909_5_gram30_run0_eq : (box18909_5_gram29_left.bind (run row18909Orientation.signs 7 0x7653639263906120619460929031)) = box18909_5_gram30_run0 := by decide +kernel

private theorem box18909_5_gram30_run : box18909_5_gram29_left.bind (run row18909Orientation.signs 7 0x7653639263906120619460929031) = box18909_5_gram30_run0 :=
  box18909_5_gram30_run0_eq

private def box18909_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram30_run0 0 0 5 9 (-23723453010993) false).map Grid.toRows)
private def box18909_5_gram30_left : Option (Grid 12) := box18909_5_gram30_leftRows.map Grid.ofRows
private theorem box18909_5_gram30_left_eq : splitChild? row18909Orientation.signs box18909_5_gram30_run0 0 0 5 9 (-23723453010993) false = box18909_5_gram30_left := by decide +kernel

private def box18909_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram30_run0 0 0 5 9 (-23723453010993) true).map Grid.toRows)
private def box18909_5_gram30_right : Option (Grid 12) := box18909_5_gram30_rightRows.map Grid.ofRows
private theorem box18909_5_gram30_right_eq : splitChild? row18909Orientation.signs box18909_5_gram30_run0 0 0 5 9 (-23723453010993) true = box18909_5_gram30_right := by decide +kernel

private def box18909_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram30_left.bind (run row18909Orientation.signs 30 0x729621969375925361729532769172912130321072962196925361729532769153917291213032102196937561727691435172969253549153917291))).map Grid.toRows)
private def box18909_5_gram31_run0 : Option (Grid 12) := box18909_5_gram31_run0Rows.map Grid.ofRows
private theorem box18909_5_gram31_run0_eq : (box18909_5_gram30_left.bind (run row18909Orientation.signs 30 0x729621969375925361729532769172912130321072962196925361729532769153917291213032102196937561727691435172969253549153917291)) = box18909_5_gram31_run0 := by decide +kernel

private theorem box18909_5_gram31_run : box18909_5_gram30_left.bind (run row18909Orientation.signs 30 0x729621969375925361729532769172912130321072962196925361729532769153917291213032102196937561727691435172969253549153917291) = box18909_5_gram31_run0 :=
  box18909_5_gram31_run0_eq

private def box18909_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram31_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram31_left : Option (Grid 12) := box18909_5_gram31_leftRows.map Grid.ofRows
private theorem box18909_5_gram31_left_eq : splitChild? row18909Orientation.signs box18909_5_gram31_run0 0 0 1 9 (34537532305427) false = box18909_5_gram31_left := by decide +kernel

private def box18909_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram31_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram31_right : Option (Grid 12) := box18909_5_gram31_rightRows.map Grid.ofRows
private theorem box18909_5_gram31_right_eq : splitChild? row18909Orientation.signs box18909_5_gram31_run0 0 0 1 9 (34537532305427) true = box18909_5_gram31_right := by decide +kernel

private def box18909_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram31_left.bind (run row18909Orientation.signs 32 0x3120219661839253814361726352953265327132659153917291435143212130321063977296429621966495937592536572617263529532769165916491549153914391729121303210729621969375619475936172953276915391729121303210))).map Grid.toRows)
private def box18909_5_gram32_run0 : Option (Grid 12) := box18909_5_gram32_run0Rows.map Grid.ofRows
private theorem box18909_5_gram32_run0_eq : (box18909_5_gram31_left.bind (run row18909Orientation.signs 32 0x3120219661839253814361726352953265327132659153917291435143212130321063977296429621966495937592536572617263529532769165916491549153914391729121303210729621969375619475936172953276915391729121303210)) = box18909_5_gram32_run0 := by decide +kernel

private def box18909_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram32_run0.bind (run row18909Orientation.signs 17 0x31202196618392538143617263529532653271326591539172914351432121303210))).map Grid.toRows)
private def box18909_5_gram32_run32 : Option (Grid 12) := box18909_5_gram32_run32Rows.map Grid.ofRows
private theorem box18909_5_gram32_run32_eq : (box18909_5_gram32_run0.bind (run row18909Orientation.signs 17 0x31202196618392538143617263529532653271326591539172914351432121303210)) = box18909_5_gram32_run32 := by decide +kernel

private theorem box18909_5_gram32_run : box18909_5_gram31_left.bind (run row18909Orientation.signs 49 0x3120219661839253814361726352953265327132659153917291435143212130321063977296429621966495937592536572617263529532769165916491549153914391729121303210729621969375619475936172953276915391729121303210) = box18909_5_gram32_run32 :=
  run_from_eq row18909Orientation.signs 32 17 0x3120219661839253814361726352953265327132659153917291435143212130321063977296429621966495937592536572617263529532769165916491549153914391729121303210729621969375619475936172953276915391729121303210 box18909_5_gram32_run0_eq (box18909_5_gram32_run32_eq)

def box18909_5_gram32 : Tree 12 := .close 49 0x3120219661839253814361726352953265327132659153917291435143212130321063977296429621966495937592536572617263529532769165916491549153914391729121303210729621969375619475936172953276915391729121303210
private theorem box18909_5_gram32_checked : box18909_5_gram32.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram32_run (by decide +kernel)

private def box18909_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram31_right.bind (run row18909Orientation.signs 10 0x2196619464936172635265915391729121303210))).map Grid.toRows)
private def box18909_5_gram33_run0 : Option (Grid 12) := box18909_5_gram33_run0Rows.map Grid.ofRows
private theorem box18909_5_gram33_run0_eq : (box18909_5_gram31_right.bind (run row18909Orientation.signs 10 0x2196619464936172635265915391729121303210)) = box18909_5_gram33_run0 := by decide +kernel

private theorem box18909_5_gram33_run : box18909_5_gram31_right.bind (run row18909Orientation.signs 10 0x2196619464936172635265915391729121303210) = box18909_5_gram33_run0 :=
  box18909_5_gram33_run0_eq

def box18909_5_gram33 : Tree 12 := .close 10 0x2196619464936172635265915391729121303210
private theorem box18909_5_gram33_checked : box18909_5_gram33.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram33_run (by decide +kernel)

def box18909_5_gram31 : Tree 12 := .split 30 0x729621969375925361729532769172912130321072962196925361729532769153917291213032102196937561727691435172969253549153917291 1 9 (34537532305427) box18909_5_gram32 box18909_5_gram33
private theorem box18909_5_gram31_checked : box18909_5_gram31.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram31_run box18909_5_gram31_left_eq box18909_5_gram31_right_eq box18909_5_gram32_checked box18909_5_gram33_checked

private def box18909_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram30_right.bind (run row18909Orientation.signs 30 0x729621969253617272912130321021966172769172912130321072962196925361727691729121303210729621969253617276917296617276917291))).map Grid.toRows)
private def box18909_5_gram34_run0 : Option (Grid 12) := box18909_5_gram34_run0Rows.map Grid.ofRows
private theorem box18909_5_gram34_run0_eq : (box18909_5_gram30_right.bind (run row18909Orientation.signs 30 0x729621969253617272912130321021966172769172912130321072962196925361727691729121303210729621969253617276917296617276917291)) = box18909_5_gram34_run0 := by decide +kernel

private theorem box18909_5_gram34_run : box18909_5_gram30_right.bind (run row18909Orientation.signs 30 0x729621969253617272912130321021966172769172912130321072962196925361727691729121303210729621969253617276917296617276917291) = box18909_5_gram34_run0 :=
  box18909_5_gram34_run0_eq

private def box18909_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram34_run0 0 0 3 9 (-42437991072072) false).map Grid.toRows)
private def box18909_5_gram34_left : Option (Grid 12) := box18909_5_gram34_leftRows.map Grid.ofRows
private theorem box18909_5_gram34_left_eq : splitChild? row18909Orientation.signs box18909_5_gram34_run0 0 0 3 9 (-42437991072072) false = box18909_5_gram34_left := by decide +kernel

private def box18909_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram34_run0 0 0 3 9 (-42437991072072) true).map Grid.toRows)
private def box18909_5_gram34_right : Option (Grid 12) := box18909_5_gram34_rightRows.map Grid.ofRows
private theorem box18909_5_gram34_right_eq : splitChild? row18909Orientation.signs box18909_5_gram34_run0 0 0 3 9 (-42437991072072) true = box18909_5_gram34_right := by decide +kernel

private def box18909_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram34_left.bind (run row18909Orientation.signs 26 0x72962196729361727691213032102196729361727691213032107296219672939253617221303210729621967293639792536172))).map Grid.toRows)
private def box18909_5_gram35_run0 : Option (Grid 12) := box18909_5_gram35_run0Rows.map Grid.ofRows
private theorem box18909_5_gram35_run0_eq : (box18909_5_gram34_left.bind (run row18909Orientation.signs 26 0x72962196729361727691213032102196729361727691213032107296219672939253617221303210729621967293639792536172)) = box18909_5_gram35_run0 := by decide +kernel

private theorem box18909_5_gram35_run : box18909_5_gram34_left.bind (run row18909Orientation.signs 26 0x72962196729361727691213032102196729361727691213032107296219672939253617221303210729621967293639792536172) = box18909_5_gram35_run0 :=
  box18909_5_gram35_run0_eq

private def box18909_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram35_run0 0 0 1 9 (34537532305427) false).map Grid.toRows)
private def box18909_5_gram35_left : Option (Grid 12) := box18909_5_gram35_leftRows.map Grid.ofRows
private theorem box18909_5_gram35_left_eq : splitChild? row18909Orientation.signs box18909_5_gram35_run0 0 0 1 9 (34537532305427) false = box18909_5_gram35_left := by decide +kernel

private def box18909_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_5_gram35_run0 0 0 1 9 (34537532305427) true).map Grid.toRows)
private def box18909_5_gram35_right : Option (Grid 12) := box18909_5_gram35_rightRows.map Grid.ofRows
private theorem box18909_5_gram35_right_eq : splitChild? row18909Orientation.signs box18909_5_gram35_run0 0 0 1 9 (34537532305427) true = box18909_5_gram35_right := by decide +kernel

private def box18909_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram35_left.bind (run row18909Orientation.signs 27 0x648086406495869460526532659150314031432150219840213032104296219664954395619461726532659164915491539172919031))).map Grid.toRows)
private def box18909_5_gram36_run0 : Option (Grid 12) := box18909_5_gram36_run0Rows.map Grid.ofRows
private theorem box18909_5_gram36_run0_eq : (box18909_5_gram35_left.bind (run row18909Orientation.signs 27 0x648086406495869460526532659150314031432150219840213032104296219664954395619461726532659164915491539172919031)) = box18909_5_gram36_run0 := by decide +kernel

private theorem box18909_5_gram36_run : box18909_5_gram35_left.bind (run row18909Orientation.signs 27 0x648086406495869460526532659150314031432150219840213032104296219664954395619461726532659164915491539172919031) = box18909_5_gram36_run0 :=
  box18909_5_gram36_run0_eq

def box18909_5_gram36 : Tree 12 := .close 27 0x648086406495869460526532659150314031432150219840213032104296219664954395619461726532659164915491539172919031
private theorem box18909_5_gram36_checked : box18909_5_gram36.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box18909_5_gram36_run (by decide +kernel)

private def box18909_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram35_right.bind (run row18909Orientation.signs 14 0x21656594619464536172635265327691659154915391439121303210))).map Grid.toRows)
private def box18909_5_gram37_run0 : Option (Grid 12) := box18909_5_gram37_run0Rows.map Grid.ofRows
private theorem box18909_5_gram37_run0_eq : (box18909_5_gram35_right.bind (run row18909Orientation.signs 14 0x21656594619464536172635265327691659154915391439121303210)) = box18909_5_gram37_run0 := by decide +kernel

private theorem box18909_5_gram37_run : box18909_5_gram35_right.bind (run row18909Orientation.signs 14 0x21656594619464536172635265327691659154915391439121303210) = box18909_5_gram37_run0 :=
  box18909_5_gram37_run0_eq

def box18909_5_gram37 : Tree 12 := .close 14 0x21656594619464536172635265327691659154915391439121303210
private theorem box18909_5_gram37_checked : box18909_5_gram37.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram37_run (by decide +kernel)

def box18909_5_gram35 : Tree 12 := .split 26 0x72962196729361727691213032102196729361727691213032107296219672939253617221303210729621967293639792536172 1 9 (34537532305427) box18909_5_gram36 box18909_5_gram37
private theorem box18909_5_gram35_checked : box18909_5_gram35.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram35_run box18909_5_gram35_left_eq box18909_5_gram35_right_eq box18909_5_gram36_checked box18909_5_gram37_checked

private def box18909_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram34_right.bind (run row18909Orientation.signs 24 0x962121303210219661949253617264915391729172612130321021966194729371939173617276916491729121303210))).map Grid.toRows)
private def box18909_5_gram38_run0 : Option (Grid 12) := box18909_5_gram38_run0Rows.map Grid.ofRows
private theorem box18909_5_gram38_run0_eq : (box18909_5_gram34_right.bind (run row18909Orientation.signs 24 0x962121303210219661949253617264915391729172612130321021966194729371939173617276916491729121303210)) = box18909_5_gram38_run0 := by decide +kernel

private theorem box18909_5_gram38_run : box18909_5_gram34_right.bind (run row18909Orientation.signs 24 0x962121303210219661949253617264915391729172612130321021966194729371939173617276916491729121303210) = box18909_5_gram38_run0 :=
  box18909_5_gram38_run0_eq

def box18909_5_gram38 : Tree 12 := .close 24 0x962121303210219661949253617264915391729172612130321021966194729371939173617276916491729121303210
private theorem box18909_5_gram38_checked : box18909_5_gram38.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram34_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram38_run (by decide +kernel)

def box18909_5_gram34 : Tree 12 := .split 30 0x729621969253617272912130321021966172769172912130321072962196925361727691729121303210729621969253617276917296617276917291 3 9 (-42437991072072) box18909_5_gram35 box18909_5_gram38
private theorem box18909_5_gram34_checked : box18909_5_gram34.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram30_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram34_run box18909_5_gram34_left_eq box18909_5_gram34_right_eq box18909_5_gram35_checked box18909_5_gram38_checked

def box18909_5_gram30 : Tree 12 := .split 7 0x7653639263906120619460929031 5 9 (-23723453010993) box18909_5_gram31 box18909_5_gram34
private theorem box18909_5_gram30_checked : box18909_5_gram30.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram30_run box18909_5_gram30_left_eq box18909_5_gram30_right_eq box18909_5_gram31_checked box18909_5_gram34_checked

private def box18909_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_5_gram29_right.bind (run row18909Orientation.signs 31 0x7261763172316321213032107296219661946493619363526591213032106594619464936193215363929532539143914351639093759253549153919031))).map Grid.toRows)
private def box18909_5_gram39_run0 : Option (Grid 12) := box18909_5_gram39_run0Rows.map Grid.ofRows
private theorem box18909_5_gram39_run0_eq : (box18909_5_gram29_right.bind (run row18909Orientation.signs 31 0x7261763172316321213032107296219661946493619363526591213032106594619464936193215363929532539143914351639093759253549153919031)) = box18909_5_gram39_run0 := by decide +kernel

private theorem box18909_5_gram39_run : box18909_5_gram29_right.bind (run row18909Orientation.signs 31 0x7261763172316321213032107296219661946493619363526591213032106594619464936193215363929532539143914351639093759253549153919031) = box18909_5_gram39_run0 :=
  box18909_5_gram39_run0_eq

def box18909_5_gram39 : Tree 12 := .close 31 0x7261763172316321213032107296219661946493619363526591213032106594619464936193215363929532539143914351639093759253549153919031
private theorem box18909_5_gram39_checked : box18909_5_gram39.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram29_right = true :=
  Tree.checkToFrom_close_eq box18909_5_gram39_run (by decide +kernel)

def box18909_5_gram29 : Tree 12 := .split 2 0x92539532 1 9 (50091510373168) box18909_5_gram30 box18909_5_gram39
private theorem box18909_5_gram29_checked : box18909_5_gram29.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram21_right = true :=
  Tree.checkToFrom_split_eq box18909_5_gram29_run box18909_5_gram29_left_eq box18909_5_gram29_right_eq box18909_5_gram30_checked box18909_5_gram39_checked

def box18909_5_gram21 : Tree 12 := .split 0 0x0 3 9 (-60775130990273) box18909_5_gram22 box18909_5_gram29
theorem box18909_5_gram21_checked : box18909_5_gram21.checkToFrom row18909Orientation.signs (fun _ => false) box18909_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box18909_5_gram21_run box18909_5_gram21_left_eq box18909_5_gram21_right_eq box18909_5_gram22_checked box18909_5_gram29_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
