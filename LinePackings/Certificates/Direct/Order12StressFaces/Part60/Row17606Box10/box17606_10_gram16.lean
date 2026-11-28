module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17606Box10.Bounds

/-! # Gram checks for row 17606 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17606_10_gram16_run : box17606_10_gram0_right.bind (run row17606Orientation.signs 0 0x0) = box17606_10_gram0_right :=
  run_from_zero row17606Orientation.signs 0 box17606_10_gram0_right

private def box17606_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram0_right 0 0 1 5 (118224929257558) false).map Grid.toRows)
private def box17606_10_gram16_left : Option (Grid 12) := box17606_10_gram16_leftRows.map Grid.ofRows
private theorem box17606_10_gram16_left_eq : splitChild? row17606Orientation.signs box17606_10_gram0_right 0 0 1 5 (118224929257558) false = box17606_10_gram16_left := by decide +kernel

private def box17606_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram0_right 0 0 1 5 (118224929257558) true).map Grid.toRows)
private def box17606_10_gram16_right : Option (Grid 12) := box17606_10_gram16_rightRows.map Grid.ofRows
private theorem box17606_10_gram16_right_eq : splitChild? row17606Orientation.signs box17606_10_gram0_right 0 0 1 5 (118224929257558) true = box17606_10_gram16_right := by decide +kernel

private def box17606_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram16_left.bind (run row17606Orientation.signs 4 0x4031431040314051))).map Grid.toRows)
private def box17606_10_gram17_run0 : Option (Grid 12) := box17606_10_gram17_run0Rows.map Grid.ofRows
private theorem box17606_10_gram17_run0_eq : (box17606_10_gram16_left.bind (run row17606Orientation.signs 4 0x4031431040314051)) = box17606_10_gram17_run0 := by decide +kernel

private theorem box17606_10_gram17_run : box17606_10_gram16_left.bind (run row17606Orientation.signs 4 0x4031431040314051) = box17606_10_gram17_run0 :=
  box17606_10_gram17_run0_eq

private def box17606_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram17_run0 0 0 1 5 (73411554828950) false).map Grid.toRows)
private def box17606_10_gram17_left : Option (Grid 12) := box17606_10_gram17_leftRows.map Grid.ofRows
private theorem box17606_10_gram17_left_eq : splitChild? row17606Orientation.signs box17606_10_gram17_run0 0 0 1 5 (73411554828950) false = box17606_10_gram17_left := by decide +kernel

private def box17606_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram17_run0 0 0 1 5 (73411554828950) true).map Grid.toRows)
private def box17606_10_gram17_right : Option (Grid 12) := box17606_10_gram17_rightRows.map Grid.ofRows
private theorem box17606_10_gram17_right_eq : splitChild? row17606Orientation.signs box17606_10_gram17_run0 0 0 1 5 (73411554828950) true = box17606_10_gram17_right := by decide +kernel

private def box17606_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310))).map Grid.toRows)
private def box17606_10_gram18_run0 : Option (Grid 12) := box17606_10_gram18_run0Rows.map Grid.ofRows
private theorem box17606_10_gram18_run0_eq : (box17606_10_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310)) = box17606_10_gram18_run0 := by decide +kernel

private theorem box17606_10_gram18_run : box17606_10_gram17_left.bind (run row17606Orientation.signs 9 0x946064509430431060524051504140314310) = box17606_10_gram18_run0 :=
  box17606_10_gram18_run0_eq

def box17606_10_gram18 : Tree 12 := .close 9 0x946064509430431060524051504140314310
private theorem box17606_10_gram18_checked : box17606_10_gram18.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram18_run (by decide +kernel)

private def box17606_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram17_right.bind (run row17606Orientation.signs 21 0x91a4504140314310a185a875605285b18521215082b15041403121504310b15440515041403194604310))).map Grid.toRows)
private def box17606_10_gram19_run0 : Option (Grid 12) := box17606_10_gram19_run0Rows.map Grid.ofRows
private theorem box17606_10_gram19_run0_eq : (box17606_10_gram17_right.bind (run row17606Orientation.signs 21 0x91a4504140314310a185a875605285b18521215082b15041403121504310b15440515041403194604310)) = box17606_10_gram19_run0 := by decide +kernel

private theorem box17606_10_gram19_run : box17606_10_gram17_right.bind (run row17606Orientation.signs 21 0x91a4504140314310a185a875605285b18521215082b15041403121504310b15440515041403194604310) = box17606_10_gram19_run0 :=
  box17606_10_gram19_run0_eq

private def box17606_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram19_run0 0 0 0 5 (149496826404697) false).map Grid.toRows)
private def box17606_10_gram19_left : Option (Grid 12) := box17606_10_gram19_leftRows.map Grid.ofRows
private theorem box17606_10_gram19_left_eq : splitChild? row17606Orientation.signs box17606_10_gram19_run0 0 0 0 5 (149496826404697) false = box17606_10_gram19_left := by decide +kernel

private def box17606_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram19_run0 0 0 0 5 (149496826404697) true).map Grid.toRows)
private def box17606_10_gram19_right : Option (Grid 12) := box17606_10_gram19_rightRows.map Grid.ofRows
private theorem box17606_10_gram19_right_eq : splitChild? row17606Orientation.signs box17606_10_gram19_run0 0 0 0 5 (149496826404697) true = box17606_10_gram19_right := by decide +kernel

private def box17606_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram19_left.bind (run row17606Orientation.signs 8 0x90659581985395609540605294605310))).map Grid.toRows)
private def box17606_10_gram20_run0 : Option (Grid 12) := box17606_10_gram20_run0Rows.map Grid.ofRows
private theorem box17606_10_gram20_run0_eq : (box17606_10_gram19_left.bind (run row17606Orientation.signs 8 0x90659581985395609540605294605310)) = box17606_10_gram20_run0 := by decide +kernel

private theorem box17606_10_gram20_run : box17606_10_gram19_left.bind (run row17606Orientation.signs 8 0x90659581985395609540605294605310) = box17606_10_gram20_run0 :=
  box17606_10_gram20_run0_eq

def box17606_10_gram20 : Tree 12 := .close 8 0x90659581985395609540605294605310
private theorem box17606_10_gram20_checked : box17606_10_gram20.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram20_run (by decide +kernel)

private def box17606_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram19_right.bind (run row17606Orientation.signs 32 0x529695819241946091604250615021505140943043106193985395439043605253415041403194606340631053104310619361526052405150414031215063404310))).map Grid.toRows)
private def box17606_10_gram21_run0 : Option (Grid 12) := box17606_10_gram21_run0Rows.map Grid.ofRows
private theorem box17606_10_gram21_run0_eq : (box17606_10_gram19_right.bind (run row17606Orientation.signs 32 0x529695819241946091604250615021505140943043106193985395439043605253415041403194606340631053104310619361526052405150414031215063404310)) = box17606_10_gram21_run0 := by decide +kernel

private def box17606_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram21_run0.bind (run row17606Orientation.signs 1 0x5296))).map Grid.toRows)
private def box17606_10_gram21_run32 : Option (Grid 12) := box17606_10_gram21_run32Rows.map Grid.ofRows
private theorem box17606_10_gram21_run32_eq : (box17606_10_gram21_run0.bind (run row17606Orientation.signs 1 0x5296)) = box17606_10_gram21_run32 := by decide +kernel

private theorem box17606_10_gram21_run : box17606_10_gram19_right.bind (run row17606Orientation.signs 33 0x529695819241946091604250615021505140943043106193985395439043605253415041403194606340631053104310619361526052405150414031215063404310) = box17606_10_gram21_run32 :=
  run_from_eq row17606Orientation.signs 32 1 0x529695819241946091604250615021505140943043106193985395439043605253415041403194606340631053104310619361526052405150414031215063404310 box17606_10_gram21_run0_eq (box17606_10_gram21_run32_eq)

def box17606_10_gram21 : Tree 12 := .close 33 0x529695819241946091604250615021505140943043106193985395439043605253415041403194606340631053104310619361526052405150414031215063404310
private theorem box17606_10_gram21_checked : box17606_10_gram21.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram21_run (by decide +kernel)

def box17606_10_gram19 : Tree 12 := .split 21 0x91a4504140314310a185a875605285b18521215082b15041403121504310b15440515041403194604310 0 5 (149496826404697) box17606_10_gram20 box17606_10_gram21
private theorem box17606_10_gram19_checked : box17606_10_gram19.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram19_run box17606_10_gram19_left_eq box17606_10_gram19_right_eq box17606_10_gram20_checked box17606_10_gram21_checked

def box17606_10_gram17 : Tree 12 := .split 4 0x4031431040314051 1 5 (73411554828950) box17606_10_gram18 box17606_10_gram19
private theorem box17606_10_gram17_checked : box17606_10_gram17.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram17_run box17606_10_gram17_left_eq box17606_10_gram17_right_eq box17606_10_gram18_checked box17606_10_gram19_checked

private theorem box17606_10_gram22_run : box17606_10_gram16_right.bind (run row17606Orientation.signs 0 0x0) = box17606_10_gram16_right :=
  run_from_zero row17606Orientation.signs 0 box17606_10_gram16_right

private def box17606_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram16_right 0 0 0 5 (163038303686166) false).map Grid.toRows)
private def box17606_10_gram22_left : Option (Grid 12) := box17606_10_gram22_leftRows.map Grid.ofRows
private theorem box17606_10_gram22_left_eq : splitChild? row17606Orientation.signs box17606_10_gram16_right 0 0 0 5 (163038303686166) false = box17606_10_gram22_left := by decide +kernel

private def box17606_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram16_right 0 0 0 5 (163038303686166) true).map Grid.toRows)
private def box17606_10_gram22_right : Option (Grid 12) := box17606_10_gram22_rightRows.map Grid.ofRows
private theorem box17606_10_gram22_right_eq : splitChild? row17606Orientation.signs box17606_10_gram16_right 0 0 0 5 (163038303686166) true = box17606_10_gram22_right := by decide +kernel

private def box17606_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram22_left.bind (run row17606Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17606_10_gram23_run0 : Option (Grid 12) := box17606_10_gram23_run0Rows.map Grid.ofRows
private theorem box17606_10_gram23_run0_eq : (box17606_10_gram22_left.bind (run row17606Orientation.signs 1 0x6052)) = box17606_10_gram23_run0 := by decide +kernel

private theorem box17606_10_gram23_run : box17606_10_gram22_left.bind (run row17606Orientation.signs 1 0x6052) = box17606_10_gram23_run0 :=
  box17606_10_gram23_run0_eq

private def box17606_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram23_run0 0 0 1 5 (163038303686166) false).map Grid.toRows)
private def box17606_10_gram23_left : Option (Grid 12) := box17606_10_gram23_leftRows.map Grid.ofRows
private theorem box17606_10_gram23_left_eq : splitChild? row17606Orientation.signs box17606_10_gram23_run0 0 0 1 5 (163038303686166) false = box17606_10_gram23_left := by decide +kernel

private def box17606_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram23_run0 0 0 1 5 (163038303686166) true).map Grid.toRows)
private def box17606_10_gram23_right : Option (Grid 12) := box17606_10_gram23_rightRows.map Grid.ofRows
private theorem box17606_10_gram23_right_eq : splitChild? row17606Orientation.signs box17606_10_gram23_run0 0 0 1 5 (163038303686166) true = box17606_10_gram23_right := by decide +kernel

private def box17606_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051))).map Grid.toRows)
private def box17606_10_gram24_run0 : Option (Grid 12) := box17606_10_gram24_run0Rows.map Grid.ofRows
private theorem box17606_10_gram24_run0_eq : (box17606_10_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051)) = box17606_10_gram24_run0 := by decide +kernel

private theorem box17606_10_gram24_run : box17606_10_gram23_left.bind (run row17606Orientation.signs 3 0x9460b1544051) = box17606_10_gram24_run0 :=
  box17606_10_gram24_run0_eq

private def box17606_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram24_run0 0 0 0 5 (140631616471862) false).map Grid.toRows)
private def box17606_10_gram24_left : Option (Grid 12) := box17606_10_gram24_leftRows.map Grid.ofRows
private theorem box17606_10_gram24_left_eq : splitChild? row17606Orientation.signs box17606_10_gram24_run0 0 0 0 5 (140631616471862) false = box17606_10_gram24_left := by decide +kernel

private def box17606_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram24_run0 0 0 0 5 (140631616471862) true).map Grid.toRows)
private def box17606_10_gram24_right : Option (Grid 12) := box17606_10_gram24_rightRows.map Grid.ofRows
private theorem box17606_10_gram24_right_eq : splitChild? row17606Orientation.signs box17606_10_gram24_run0 0 0 0 5 (140631616471862) true = box17606_10_gram24_right := by decide +kernel

private def box17606_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram24_left.bind (run row17606Orientation.signs 32 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590a287a895a395a295a0958095985385b182b1956094608592905292659853859295609250213032109052926595604250954021303210605282b1405121505310))).map Grid.toRows)
private def box17606_10_gram25_run0 : Option (Grid 12) := box17606_10_gram25_run0Rows.map Grid.ofRows
private theorem box17606_10_gram25_run0_eq : (box17606_10_gram24_left.bind (run row17606Orientation.signs 32 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590a287a895a395a295a0958095985385b182b1956094608592905292659853859295609250213032109052926595604250954021303210605282b1405121505310)) = box17606_10_gram25_run0 := by decide +kernel

private def box17606_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram25_run0.bind (run row17606Orientation.signs 20 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590))).map Grid.toRows)
private def box17606_10_gram25_run32 : Option (Grid 12) := box17606_10_gram25_run32Rows.map Grid.ofRows
private theorem box17606_10_gram25_run32_eq : (box17606_10_gram25_run0.bind (run row17606Orientation.signs 20 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590)) = box17606_10_gram25_run32 := by decide +kernel

private theorem box17606_10_gram25_run : box17606_10_gram24_left.bind (run row17606Orientation.signs 52 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590a287a895a395a295a0958095985385b182b1956094608592905292659853859295609250213032109052926595604250954021303210605282b1405121505310) = box17606_10_gram25_run32 :=
  run_from_eq row17606Orientation.signs 32 20 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590a287a895a395a295a0958095985385b182b1956094608592905292659853859295609250213032109052926595604250954021303210605282b1405121505310 box17606_10_gram25_run0_eq (box17606_10_gram25_run32_eq)

def box17606_10_gram25 : Tree 12 := .close 52 0x605450a24031432164a0a690a25042502130321040a9a28790a5a095215442a3a853a05243218590a287a895a395a295a0958095985385b182b1956094608592905292659853859295609250213032109052926595604250954021303210605282b1405121505310
private theorem box17606_10_gram25_checked : box17606_10_gram25.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram25_run (by decide +kernel)

private def box17606_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram24_right.bind (run row17606Orientation.signs 5 0x94606052405282b12150))).map Grid.toRows)
private def box17606_10_gram26_run0 : Option (Grid 12) := box17606_10_gram26_run0Rows.map Grid.ofRows
private theorem box17606_10_gram26_run0_eq : (box17606_10_gram24_right.bind (run row17606Orientation.signs 5 0x94606052405282b12150)) = box17606_10_gram26_run0 := by decide +kernel

private theorem box17606_10_gram26_run : box17606_10_gram24_right.bind (run row17606Orientation.signs 5 0x94606052405282b12150) = box17606_10_gram26_run0 :=
  box17606_10_gram26_run0_eq

private def box17606_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram26_run0 0 0 1 5 (140631616471862) false).map Grid.toRows)
private def box17606_10_gram26_left : Option (Grid 12) := box17606_10_gram26_leftRows.map Grid.ofRows
private theorem box17606_10_gram26_left_eq : splitChild? row17606Orientation.signs box17606_10_gram26_run0 0 0 1 5 (140631616471862) false = box17606_10_gram26_left := by decide +kernel

private def box17606_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram26_run0 0 0 1 5 (140631616471862) true).map Grid.toRows)
private def box17606_10_gram26_right : Option (Grid 12) := box17606_10_gram26_rightRows.map Grid.ofRows
private theorem box17606_10_gram26_right_eq : splitChild? row17606Orientation.signs box17606_10_gram26_run0 0 0 1 5 (140631616471862) true = box17606_10_gram26_right := by decide +kernel

private def box17606_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram26_left.bind (run row17606Orientation.signs 32 0x90a440a3a05290524031432194603240a287a087a895a395809570959485a385a8759265985385b182b1432195609540b154425140513241a041852121505310))).map Grid.toRows)
private def box17606_10_gram27_run0 : Option (Grid 12) := box17606_10_gram27_run0Rows.map Grid.ofRows
private theorem box17606_10_gram27_run0_eq : (box17606_10_gram26_left.bind (run row17606Orientation.signs 32 0x90a440a3a05290524031432194603240a287a087a895a395809570959485a385a8759265985385b182b1432195609540b154425140513241a041852121505310)) = box17606_10_gram27_run0 := by decide +kernel

private theorem box17606_10_gram27_run : box17606_10_gram26_left.bind (run row17606Orientation.signs 32 0x90a440a3a05290524031432194603240a287a087a895a395809570959485a385a8759265985385b182b1432195609540b154425140513241a041852121505310) = box17606_10_gram27_run0 :=
  box17606_10_gram27_run0_eq

def box17606_10_gram27 : Tree 12 := .close 32 0x90a440a3a05290524031432194603240a287a087a895a395809570959485a385a8759265985385b182b1432195609540b154425140513241a041852121505310
private theorem box17606_10_gram27_checked : box17606_10_gram27.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram27_run (by decide +kernel)

private def box17606_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram26_right.bind (run row17606Orientation.signs 31 0x90a440a3a052a287a087a09580957095a8539853a543a24385b182b143213240a395a04143219560946095403210a875b15485b142514051852121505310))).map Grid.toRows)
private def box17606_10_gram28_run0 : Option (Grid 12) := box17606_10_gram28_run0Rows.map Grid.ofRows
private theorem box17606_10_gram28_run0_eq : (box17606_10_gram26_right.bind (run row17606Orientation.signs 31 0x90a440a3a052a287a087a09580957095a8539853a543a24385b182b143213240a395a04143219560946095403210a875b15485b142514051852121505310)) = box17606_10_gram28_run0 := by decide +kernel

private theorem box17606_10_gram28_run : box17606_10_gram26_right.bind (run row17606Orientation.signs 31 0x90a440a3a052a287a087a09580957095a8539853a543a24385b182b143213240a395a04143219560946095403210a875b15485b142514051852121505310) = box17606_10_gram28_run0 :=
  box17606_10_gram28_run0_eq

def box17606_10_gram28 : Tree 12 := .close 31 0x90a440a3a052a287a087a09580957095a8539853a543a24385b182b143213240a395a04143219560946095403210a875b15485b142514051852121505310
private theorem box17606_10_gram28_checked : box17606_10_gram28.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram28_run (by decide +kernel)

def box17606_10_gram26 : Tree 12 := .split 5 0x94606052405282b12150 1 5 (140631616471862) box17606_10_gram27 box17606_10_gram28
private theorem box17606_10_gram26_checked : box17606_10_gram26.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram26_run box17606_10_gram26_left_eq box17606_10_gram26_right_eq box17606_10_gram27_checked box17606_10_gram28_checked

def box17606_10_gram24 : Tree 12 := .split 3 0x9460b1544051 0 5 (140631616471862) box17606_10_gram25 box17606_10_gram26
private theorem box17606_10_gram24_checked : box17606_10_gram24.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram24_run box17606_10_gram24_left_eq box17606_10_gram24_right_eq box17606_10_gram25_checked box17606_10_gram26_checked

private def box17606_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram23_right.bind (run row17606Orientation.signs 32 0x2154425343212130532032102154425343212130532032109265215442534321956021303210215442539543432121303210215494604250213043203210b1542154405121505310))).map Grid.toRows)
private def box17606_10_gram29_run0 : Option (Grid 12) := box17606_10_gram29_run0Rows.map Grid.ofRows
private theorem box17606_10_gram29_run0_eq : (box17606_10_gram23_right.bind (run row17606Orientation.signs 32 0x2154425343212130532032102154425343212130532032109265215442534321956021303210215442539543432121303210215494604250213043203210b1542154405121505310)) = box17606_10_gram29_run0 := by decide +kernel

private def box17606_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram29_run0.bind (run row17606Orientation.signs 4 0x2154425343212130))).map Grid.toRows)
private def box17606_10_gram29_run32 : Option (Grid 12) := box17606_10_gram29_run32Rows.map Grid.ofRows
private theorem box17606_10_gram29_run32_eq : (box17606_10_gram29_run0.bind (run row17606Orientation.signs 4 0x2154425343212130)) = box17606_10_gram29_run32 := by decide +kernel

private theorem box17606_10_gram29_run : box17606_10_gram23_right.bind (run row17606Orientation.signs 36 0x2154425343212130532032102154425343212130532032109265215442534321956021303210215442539543432121303210215494604250213043203210b1542154405121505310) = box17606_10_gram29_run32 :=
  run_from_eq row17606Orientation.signs 32 4 0x2154425343212130532032102154425343212130532032109265215442534321956021303210215442539543432121303210215494604250213043203210b1542154405121505310 box17606_10_gram29_run0_eq (box17606_10_gram29_run32_eq)

private def box17606_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram29_run32 0 0 0 5 (140631616471862) false).map Grid.toRows)
private def box17606_10_gram29_left : Option (Grid 12) := box17606_10_gram29_leftRows.map Grid.ofRows
private theorem box17606_10_gram29_left_eq : splitChild? row17606Orientation.signs box17606_10_gram29_run32 0 0 0 5 (140631616471862) false = box17606_10_gram29_left := by decide +kernel

private def box17606_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram29_run32 0 0 0 5 (140631616471862) true).map Grid.toRows)
private def box17606_10_gram29_right : Option (Grid 12) := box17606_10_gram29_rightRows.map Grid.ofRows
private theorem box17606_10_gram29_right_eq : splitChild? row17606Orientation.signs box17606_10_gram29_run32 0 0 0 5 (140631616471862) true = box17606_10_gram29_right := by decide +kernel

private def box17606_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram29_left.bind (run row17606Orientation.signs 30 0x328773a5a395a543753243217350213053203210a39573957095738282b1823195609750213053205310321097a5b154605295602150213051203210))).map Grid.toRows)
private def box17606_10_gram30_run0 : Option (Grid 12) := box17606_10_gram30_run0Rows.map Grid.ofRows
private theorem box17606_10_gram30_run0_eq : (box17606_10_gram29_left.bind (run row17606Orientation.signs 30 0x328773a5a395a543753243217350213053203210a39573957095738282b1823195609750213053205310321097a5b154605295602150213051203210)) = box17606_10_gram30_run0 := by decide +kernel

private theorem box17606_10_gram30_run : box17606_10_gram29_left.bind (run row17606Orientation.signs 30 0x328773a5a395a543753243217350213053203210a39573957095738282b1823195609750213053205310321097a5b154605295602150213051203210) = box17606_10_gram30_run0 :=
  box17606_10_gram30_run0_eq

def box17606_10_gram30 : Tree 12 := .close 30 0x328773a5a395a543753243217350213053203210a39573957095738282b1823195609750213053205310321097a5b154605295602150213051203210
private theorem box17606_10_gram30_checked : box17606_10_gram30.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram30_run (by decide +kernel)

private def box17606_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram29_right.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b354425390526390b9609560213032105396926521b49052b942b642b042956094609250631092659052614295609265b065425391436152b052905260524052b64295605310))).map Grid.toRows)
private def box17606_10_gram31_run0 : Option (Grid 12) := box17606_10_gram31_run0Rows.map Grid.ofRows
private theorem box17606_10_gram31_run0_eq : (box17606_10_gram29_right.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b354425390526390b9609560213032105396926521b49052b942b642b042956094609250631092659052614295609265b065425391436152b052905260524052b64295605310)) = box17606_10_gram31_run0 := by decide +kernel

private def box17606_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram31_run0.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b35442539052))).map Grid.toRows)
private def box17606_10_gram31_run32 : Option (Grid 12) := box17606_10_gram31_run32Rows.map Grid.ofRows
private theorem box17606_10_gram31_run32_eq : (box17606_10_gram31_run0.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b35442539052)) = box17606_10_gram31_run32 := by decide +kernel

private def box17606_10_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram31_run32.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b46193))).map Grid.toRows)
private def box17606_10_gram31_run64 : Option (Grid 12) := box17606_10_gram31_run64Rows.map Grid.ofRows
private theorem box17606_10_gram31_run64_eq : (box17606_10_gram31_run32.bind (run row17606Orientation.signs 32 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b46193)) = box17606_10_gram31_run64 := by decide +kernel

private def box17606_10_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram31_run64.bind (run row17606Orientation.signs 5 0x215442a3a27373825132))).map Grid.toRows)
private def box17606_10_gram31_run96 : Option (Grid 12) := box17606_10_gram31_run96Rows.map Grid.ofRows
private theorem box17606_10_gram31_run96_eq : (box17606_10_gram31_run64.bind (run row17606Orientation.signs 5 0x215442a3a27373825132)) = box17606_10_gram31_run96 := by decide +kernel

private theorem box17606_10_gram31_run : box17606_10_gram29_right.bind (run row17606Orientation.signs 101 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b354425390526390b9609560213032105396926521b49052b942b642b042956094609250631092659052614295609265b065425391436152b052905260524052b64295605310) = box17606_10_gram31_run96 :=
  run_from_eq row17606Orientation.signs 32 69 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b354425390526390b9609560213032105396926521b49052b942b642b042956094609250631092659052614295609265b065425391436152b052905260524052b64295605310 box17606_10_gram31_run0_eq (run_from_eq row17606Orientation.signs 32 37 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b35442539052 box17606_10_gram31_run32_eq (run_from_eq row17606Orientation.signs 32 5 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b46193 box17606_10_gram31_run64_eq (box17606_10_gram31_run96_eq)))

def box17606_10_gram31 : Tree 12 := .close 101 0x215442a3a2737382513282b142b1432132402130321082a7328773a5a395b15421545193a853a2534253a5438532753282b140614321956091302130321073b8539673a5a39521b461934253a543b7929052b3424321639095609250913021303210539697a5a3956395926521b4b98342539052432163909560213032105396926521b4b354425390526390b9609560213032105396926521b49052b942b642b042956094609250631092659052614295609265b065425391436152b052905260524052b64295605310
private theorem box17606_10_gram31_checked : box17606_10_gram31.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram31_run (by decide +kernel)

def box17606_10_gram29 : Tree 12 := .split 36 0x2154425343212130532032102154425343212130532032109265215442534321956021303210215442539543432121303210215494604250213043203210b1542154405121505310 0 5 (140631616471862) box17606_10_gram30 box17606_10_gram31
private theorem box17606_10_gram29_checked : box17606_10_gram29.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram29_run box17606_10_gram29_left_eq box17606_10_gram29_right_eq box17606_10_gram30_checked box17606_10_gram31_checked

def box17606_10_gram23 : Tree 12 := .split 1 0x6052 1 5 (163038303686166) box17606_10_gram24 box17606_10_gram29
private theorem box17606_10_gram23_checked : box17606_10_gram23.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram23_run box17606_10_gram23_left_eq box17606_10_gram23_right_eq box17606_10_gram24_checked box17606_10_gram29_checked

private theorem box17606_10_gram32_run : box17606_10_gram22_right.bind (run row17606Orientation.signs 0 0x0) = box17606_10_gram22_right :=
  run_from_zero row17606Orientation.signs 0 box17606_10_gram22_right

private def box17606_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram22_right 0 0 1 5 (163038303686166) false).map Grid.toRows)
private def box17606_10_gram32_left : Option (Grid 12) := box17606_10_gram32_leftRows.map Grid.ofRows
private theorem box17606_10_gram32_left_eq : splitChild? row17606Orientation.signs box17606_10_gram22_right 0 0 1 5 (163038303686166) false = box17606_10_gram32_left := by decide +kernel

private def box17606_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram22_right 0 0 1 5 (163038303686166) true).map Grid.toRows)
private def box17606_10_gram32_right : Option (Grid 12) := box17606_10_gram32_rightRows.map Grid.ofRows
private theorem box17606_10_gram32_right_eq : splitChild? row17606Orientation.signs box17606_10_gram22_right 0 0 1 5 (163038303686166) true = box17606_10_gram32_right := by decide +kernel

private def box17606_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram32_left.bind (run row17606Orientation.signs 11 0x403143104031431082b140314310b154405242512150))).map Grid.toRows)
private def box17606_10_gram33_run0 : Option (Grid 12) := box17606_10_gram33_run0Rows.map Grid.ofRows
private theorem box17606_10_gram33_run0_eq : (box17606_10_gram32_left.bind (run row17606Orientation.signs 11 0x403143104031431082b140314310b154405242512150)) = box17606_10_gram33_run0 := by decide +kernel

private theorem box17606_10_gram33_run : box17606_10_gram32_left.bind (run row17606Orientation.signs 11 0x403143104031431082b140314310b154405242512150) = box17606_10_gram33_run0 :=
  box17606_10_gram33_run0_eq

private def box17606_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram33_run0 0 0 0 5 (185444990900470) false).map Grid.toRows)
private def box17606_10_gram33_left : Option (Grid 12) := box17606_10_gram33_leftRows.map Grid.ofRows
private theorem box17606_10_gram33_left_eq : splitChild? row17606Orientation.signs box17606_10_gram33_run0 0 0 0 5 (185444990900470) false = box17606_10_gram33_left := by decide +kernel

private def box17606_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram33_run0 0 0 0 5 (185444990900470) true).map Grid.toRows)
private def box17606_10_gram33_right : Option (Grid 12) := box17606_10_gram33_rightRows.map Grid.ofRows
private theorem box17606_10_gram33_right_eq : splitChild? row17606Orientation.signs box17606_10_gram33_run0 0 0 0 5 (185444990900470) true = box17606_10_gram33_right := by decide +kernel

private def box17606_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram33_left.bind (run row17606Orientation.signs 32 0x73854253405240314321425375324321426032404031432142603240403143214260324042534052403143213240425340524031432142503240403143214250324084b573856052405285b1403185214250215053104310))).map Grid.toRows)
private def box17606_10_gram34_run0 : Option (Grid 12) := box17606_10_gram34_run0Rows.map Grid.ofRows
private theorem box17606_10_gram34_run0_eq : (box17606_10_gram33_left.bind (run row17606Orientation.signs 32 0x73854253405240314321425375324321426032404031432142603240403143214260324042534052403143213240425340524031432142503240403143214250324084b573856052405285b1403185214250215053104310)) = box17606_10_gram34_run0 := by decide +kernel

private def box17606_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram34_run0.bind (run row17606Orientation.signs 12 0x738542534052403143214253753243214260324040314321))).map Grid.toRows)
private def box17606_10_gram34_run32 : Option (Grid 12) := box17606_10_gram34_run32Rows.map Grid.ofRows
private theorem box17606_10_gram34_run32_eq : (box17606_10_gram34_run0.bind (run row17606Orientation.signs 12 0x738542534052403143214253753243214260324040314321)) = box17606_10_gram34_run32 := by decide +kernel

private theorem box17606_10_gram34_run : box17606_10_gram33_left.bind (run row17606Orientation.signs 44 0x73854253405240314321425375324321426032404031432142603240403143214260324042534052403143213240425340524031432142503240403143214250324084b573856052405285b1403185214250215053104310) = box17606_10_gram34_run32 :=
  run_from_eq row17606Orientation.signs 32 12 0x73854253405240314321425375324321426032404031432142603240403143214260324042534052403143213240425340524031432142503240403143214250324084b573856052405285b1403185214250215053104310 box17606_10_gram34_run0_eq (box17606_10_gram34_run32_eq)

private def box17606_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram34_run32 0 0 1 5 (140631616471862) false).map Grid.toRows)
private def box17606_10_gram34_left : Option (Grid 12) := box17606_10_gram34_leftRows.map Grid.ofRows
private theorem box17606_10_gram34_left_eq : splitChild? row17606Orientation.signs box17606_10_gram34_run32 0 0 1 5 (140631616471862) false = box17606_10_gram34_left := by decide +kernel

private def box17606_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram34_run32 0 0 1 5 (140631616471862) true).map Grid.toRows)
private def box17606_10_gram34_right : Option (Grid 12) := box17606_10_gram34_rightRows.map Grid.ofRows
private theorem box17606_10_gram34_right_eq : splitChild? row17606Orientation.signs box17606_10_gram34_run32 0 0 1 5 (140631616471862) true = box17606_10_gram34_right := by decide +kernel

private def box17606_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram34_left.bind (run row17606Orientation.signs 19 0x4031432143a9a385a875753285b1946032407385b154904385b1405140314321946021505310))).map Grid.toRows)
private def box17606_10_gram35_run0 : Option (Grid 12) := box17606_10_gram35_run0Rows.map Grid.ofRows
private theorem box17606_10_gram35_run0_eq : (box17606_10_gram34_left.bind (run row17606Orientation.signs 19 0x4031432143a9a385a875753285b1946032407385b154904385b1405140314321946021505310)) = box17606_10_gram35_run0 := by decide +kernel

private theorem box17606_10_gram35_run : box17606_10_gram34_left.bind (run row17606Orientation.signs 19 0x4031432143a9a385a875753285b1946032407385b154904385b1405140314321946021505310) = box17606_10_gram35_run0 :=
  box17606_10_gram35_run0_eq

def box17606_10_gram35 : Tree 12 := .close 19 0x4031432143a9a385a875753285b1946032407385b154904385b1405140314321946021505310
private theorem box17606_10_gram35_checked : box17606_10_gram35.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram34_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram35_run (by decide +kernel)

private def box17606_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram34_right.bind (run row17606Orientation.signs 32 0x304143a9a385a8754052753285b19460324073858154425390434052753285b1403143219460324084b573858154425390434052753285b1403143219460324084b57385b15481542154425390434052753285b140314321946032405310))).map Grid.toRows)
private def box17606_10_gram36_run0 : Option (Grid 12) := box17606_10_gram36_run0Rows.map Grid.ofRows
private theorem box17606_10_gram36_run0_eq : (box17606_10_gram34_right.bind (run row17606Orientation.signs 32 0x304143a9a385a8754052753285b19460324073858154425390434052753285b1403143219460324084b573858154425390434052753285b1403143219460324084b57385b15481542154425390434052753285b140314321946032405310)) = box17606_10_gram36_run0 := by decide +kernel

private def box17606_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram36_run0.bind (run row17606Orientation.signs 15 0x304143a9a385a8754052753285b194603240738581544253904340527532))).map Grid.toRows)
private def box17606_10_gram36_run32 : Option (Grid 12) := box17606_10_gram36_run32Rows.map Grid.ofRows
private theorem box17606_10_gram36_run32_eq : (box17606_10_gram36_run0.bind (run row17606Orientation.signs 15 0x304143a9a385a8754052753285b194603240738581544253904340527532)) = box17606_10_gram36_run32 := by decide +kernel

private theorem box17606_10_gram36_run : box17606_10_gram34_right.bind (run row17606Orientation.signs 47 0x304143a9a385a8754052753285b19460324073858154425390434052753285b1403143219460324084b573858154425390434052753285b1403143219460324084b57385b15481542154425390434052753285b140314321946032405310) = box17606_10_gram36_run32 :=
  run_from_eq row17606Orientation.signs 32 15 0x304143a9a385a8754052753285b19460324073858154425390434052753285b1403143219460324084b573858154425390434052753285b1403143219460324084b57385b15481542154425390434052753285b140314321946032405310 box17606_10_gram36_run0_eq (box17606_10_gram36_run32_eq)

def box17606_10_gram36 : Tree 12 := .close 47 0x304143a9a385a8754052753285b19460324073858154425390434052753285b1403143219460324084b573858154425390434052753285b1403143219460324084b57385b15481542154425390434052753285b140314321946032405310
private theorem box17606_10_gram36_checked : box17606_10_gram36.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram34_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram36_run (by decide +kernel)

def box17606_10_gram34 : Tree 12 := .split 44 0x73854253405240314321425375324321426032404031432142603240403143214260324042534052403143213240425340524031432142503240403143214250324084b573856052405285b1403185214250215053104310 1 5 (140631616471862) box17606_10_gram35 box17606_10_gram36
private theorem box17606_10_gram34_checked : box17606_10_gram34.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram33_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram34_run box17606_10_gram34_left_eq box17606_10_gram34_right_eq box17606_10_gram35_checked box17606_10_gram36_checked

private def box17606_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram33_right.bind (run row17606Orientation.signs 18 0x529692609240943043109043406260424031432194604260425032404065605242502150))).map Grid.toRows)
private def box17606_10_gram37_run0 : Option (Grid 12) := box17606_10_gram37_run0Rows.map Grid.ofRows
private theorem box17606_10_gram37_run0_eq : (box17606_10_gram33_right.bind (run row17606Orientation.signs 18 0x529692609240943043109043406260424031432194604260425032404065605242502150)) = box17606_10_gram37_run0 := by decide +kernel

private theorem box17606_10_gram37_run : box17606_10_gram33_right.bind (run row17606Orientation.signs 18 0x529692609240943043109043406260424031432194604260425032404065605242502150) = box17606_10_gram37_run0 :=
  box17606_10_gram37_run0_eq

def box17606_10_gram37 : Tree 12 := .close 18 0x529692609240943043109043406260424031432194604260425032404065605242502150
private theorem box17606_10_gram37_checked : box17606_10_gram37.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram33_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram37_run (by decide +kernel)

def box17606_10_gram33 : Tree 12 := .split 11 0x403143104031431082b140314310b154405242512150 0 5 (185444990900470) box17606_10_gram34 box17606_10_gram37
private theorem box17606_10_gram33_checked : box17606_10_gram33.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram32_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram33_run box17606_10_gram33_left_eq box17606_10_gram33_right_eq box17606_10_gram34_checked box17606_10_gram37_checked

private def box17606_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram32_right.bind (run row17606Orientation.signs 32 0x2130321021b4b054425332105396634243212130321021544253403143212130321053b821544253b32143212130431032102154425121303210b1542154405221305310))).map Grid.toRows)
private def box17606_10_gram38_run0 : Option (Grid 12) := box17606_10_gram38_run0Rows.map Grid.ofRows
private theorem box17606_10_gram38_run0_eq : (box17606_10_gram32_right.bind (run row17606Orientation.signs 32 0x2130321021b4b054425332105396634243212130321021544253403143212130321053b821544253b32143212130431032102154425121303210b1542154405221305310)) = box17606_10_gram38_run0 := by decide +kernel

private def box17606_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram38_run0.bind (run row17606Orientation.signs 2 0x21303210))).map Grid.toRows)
private def box17606_10_gram38_run32 : Option (Grid 12) := box17606_10_gram38_run32Rows.map Grid.ofRows
private theorem box17606_10_gram38_run32_eq : (box17606_10_gram38_run0.bind (run row17606Orientation.signs 2 0x21303210)) = box17606_10_gram38_run32 := by decide +kernel

private theorem box17606_10_gram38_run : box17606_10_gram32_right.bind (run row17606Orientation.signs 34 0x2130321021b4b054425332105396634243212130321021544253403143212130321053b821544253b32143212130431032102154425121303210b1542154405221305310) = box17606_10_gram38_run32 :=
  run_from_eq row17606Orientation.signs 32 2 0x2130321021b4b054425332105396634243212130321021544253403143212130321053b821544253b32143212130431032102154425121303210b1542154405221305310 box17606_10_gram38_run0_eq (box17606_10_gram38_run32_eq)

private def box17606_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram38_run32 0 0 0 5 (185444990900470) false).map Grid.toRows)
private def box17606_10_gram38_left : Option (Grid 12) := box17606_10_gram38_leftRows.map Grid.ofRows
private theorem box17606_10_gram38_left_eq : splitChild? row17606Orientation.signs box17606_10_gram38_run32 0 0 0 5 (185444990900470) false = box17606_10_gram38_left := by decide +kernel

private def box17606_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram38_run32 0 0 0 5 (185444990900470) true).map Grid.toRows)
private def box17606_10_gram38_right : Option (Grid 12) := box17606_10_gram38_rightRows.map Grid.ofRows
private theorem box17606_10_gram38_right_eq : splitChild? row17606Orientation.signs box17606_10_gram38_run32 0 0 0 5 (185444990900470) true = box17606_10_gram38_right := by decide +kernel

private def box17606_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram38_left.bind (run row17606Orientation.signs 7 0x425395436052853282b194605310))).map Grid.toRows)
private def box17606_10_gram39_run0 : Option (Grid 12) := box17606_10_gram39_run0Rows.map Grid.ofRows
private theorem box17606_10_gram39_run0_eq : (box17606_10_gram38_left.bind (run row17606Orientation.signs 7 0x425395436052853282b194605310)) = box17606_10_gram39_run0 := by decide +kernel

private theorem box17606_10_gram39_run : box17606_10_gram38_left.bind (run row17606Orientation.signs 7 0x425395436052853282b194605310) = box17606_10_gram39_run0 :=
  box17606_10_gram39_run0_eq

private def box17606_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram39_run0 0 0 1 5 (185444990900470) false).map Grid.toRows)
private def box17606_10_gram39_left : Option (Grid 12) := box17606_10_gram39_leftRows.map Grid.ofRows
private theorem box17606_10_gram39_left_eq : splitChild? row17606Orientation.signs box17606_10_gram39_run0 0 0 1 5 (185444990900470) false = box17606_10_gram39_left := by decide +kernel

private def box17606_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram39_run0 0 0 1 5 (185444990900470) true).map Grid.toRows)
private def box17606_10_gram39_right : Option (Grid 12) := box17606_10_gram39_rightRows.map Grid.ofRows
private theorem box17606_10_gram39_right_eq : splitChild? row17606Orientation.signs box17606_10_gram39_run0 0 0 1 5 (185444990900470) true = box17606_10_gram39_right := by decide +kernel

private def box17606_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram39_left.bind (run row17606Orientation.signs 32 0x84b5a3957385a375753285b19560539673858154905240526342753285b184213210539673859265815421549253825342536342753284219560539684b573858253425390434052634282b14321946032105396215442534052634285b132105396b1542154425363424051432121503210))).map Grid.toRows)
private def box17606_10_gram40_run0 : Option (Grid 12) := box17606_10_gram40_run0Rows.map Grid.ofRows
private theorem box17606_10_gram40_run0_eq : (box17606_10_gram39_left.bind (run row17606Orientation.signs 32 0x84b5a3957385a375753285b19560539673858154905240526342753285b184213210539673859265815421549253825342536342753284219560539684b573858253425390434052634282b14321946032105396215442534052634285b132105396b1542154425363424051432121503210)) = box17606_10_gram40_run0 := by decide +kernel

private def box17606_10_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram40_run0.bind (run row17606Orientation.signs 25 0x84b5a3957385a375753285b19560539673858154905240526342753285b18421321053967385926581542154925382534253))).map Grid.toRows)
private def box17606_10_gram40_run32 : Option (Grid 12) := box17606_10_gram40_run32Rows.map Grid.ofRows
private theorem box17606_10_gram40_run32_eq : (box17606_10_gram40_run0.bind (run row17606Orientation.signs 25 0x84b5a3957385a375753285b19560539673858154905240526342753285b18421321053967385926581542154925382534253)) = box17606_10_gram40_run32 := by decide +kernel

private theorem box17606_10_gram40_run : box17606_10_gram39_left.bind (run row17606Orientation.signs 57 0x84b5a3957385a375753285b19560539673858154905240526342753285b184213210539673859265815421549253825342536342753284219560539684b573858253425390434052634282b14321946032105396215442534052634285b132105396b1542154425363424051432121503210) = box17606_10_gram40_run32 :=
  run_from_eq row17606Orientation.signs 32 25 0x84b5a3957385a375753285b19560539673858154905240526342753285b184213210539673859265815421549253825342536342753284219560539684b573858253425390434052634282b14321946032105396215442534052634285b132105396b1542154425363424051432121503210 box17606_10_gram40_run0_eq (box17606_10_gram40_run32_eq)

private def box17606_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram40_run32 0 0 0 5 (174241647293318) false).map Grid.toRows)
private def box17606_10_gram40_left : Option (Grid 12) := box17606_10_gram40_leftRows.map Grid.ofRows
private theorem box17606_10_gram40_left_eq : splitChild? row17606Orientation.signs box17606_10_gram40_run32 0 0 0 5 (174241647293318) false = box17606_10_gram40_left := by decide +kernel

private def box17606_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17606Orientation.signs box17606_10_gram40_run32 0 0 0 5 (174241647293318) true).map Grid.toRows)
private def box17606_10_gram40_right : Option (Grid 12) := box17606_10_gram40_rightRows.map Grid.ofRows
private theorem box17606_10_gram40_right_eq : splitChild? row17606Orientation.signs box17606_10_gram40_run32 0 0 0 5 (174241647293318) true = box17606_10_gram40_right := by decide +kernel

private def box17606_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram40_left.bind (run row17606Orientation.signs 22 0x328773a5a395a543753282b195603210a3957385a37585b48154a54390526052842143219560925021505310))).map Grid.toRows)
private def box17606_10_gram41_run0 : Option (Grid 12) := box17606_10_gram41_run0Rows.map Grid.ofRows
private theorem box17606_10_gram41_run0_eq : (box17606_10_gram40_left.bind (run row17606Orientation.signs 22 0x328773a5a395a543753282b195603210a3957385a37585b48154a54390526052842143219560925021505310)) = box17606_10_gram41_run0 := by decide +kernel

private theorem box17606_10_gram41_run : box17606_10_gram40_left.bind (run row17606Orientation.signs 22 0x328773a5a395a543753282b195603210a3957385a37585b48154a54390526052842143219560925021505310) = box17606_10_gram41_run0 :=
  box17606_10_gram41_run0_eq

def box17606_10_gram41 : Tree 12 := .close 22 0x328773a5a395a543753282b195603210a3957385a37585b48154a54390526052842143219560925021505310
private theorem box17606_10_gram41_checked : box17606_10_gram41.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram40_left = true :=
  Tree.checkToFrom_close_eq box17606_10_gram41_run (by decide +kernel)

private def box17606_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram40_right.bind (run row17606Orientation.signs 23 0x4031432121606140612043a9a385a87585b42154a85384534253a543406261526052753243219460645021505310))).map Grid.toRows)
private def box17606_10_gram42_run0 : Option (Grid 12) := box17606_10_gram42_run0Rows.map Grid.ofRows
private theorem box17606_10_gram42_run0_eq : (box17606_10_gram40_right.bind (run row17606Orientation.signs 23 0x4031432121606140612043a9a385a87585b42154a85384534253a543406261526052753243219460645021505310)) = box17606_10_gram42_run0 := by decide +kernel

private theorem box17606_10_gram42_run : box17606_10_gram40_right.bind (run row17606Orientation.signs 23 0x4031432121606140612043a9a385a87585b42154a85384534253a543406261526052753243219460645021505310) = box17606_10_gram42_run0 :=
  box17606_10_gram42_run0_eq

def box17606_10_gram42 : Tree 12 := .close 23 0x4031432121606140612043a9a385a87585b42154a85384534253a543406261526052753243219460645021505310
private theorem box17606_10_gram42_checked : box17606_10_gram42.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram42_run (by decide +kernel)

def box17606_10_gram40 : Tree 12 := .split 57 0x84b5a3957385a375753285b19560539673858154905240526342753285b184213210539673859265815421549253825342536342753284219560539684b573858253425390434052634282b14321946032105396215442534052634285b132105396b1542154425363424051432121503210 0 5 (174241647293318) box17606_10_gram41 box17606_10_gram42
private theorem box17606_10_gram40_checked : box17606_10_gram40.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram40_run box17606_10_gram40_left_eq box17606_10_gram40_right_eq box17606_10_gram41_checked box17606_10_gram42_checked

private def box17606_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram39_right.bind (run row17606Orientation.signs 11 0x6421213061204210321061b521b4b154425340525310))).map Grid.toRows)
private def box17606_10_gram43_run0 : Option (Grid 12) := box17606_10_gram43_run0Rows.map Grid.ofRows
private theorem box17606_10_gram43_run0_eq : (box17606_10_gram39_right.bind (run row17606Orientation.signs 11 0x6421213061204210321061b521b4b154425340525310)) = box17606_10_gram43_run0 := by decide +kernel

private theorem box17606_10_gram43_run : box17606_10_gram39_right.bind (run row17606Orientation.signs 11 0x6421213061204210321061b521b4b154425340525310) = box17606_10_gram43_run0 :=
  box17606_10_gram43_run0_eq

def box17606_10_gram43 : Tree 12 := .close 11 0x6421213061204210321061b521b4b154425340525310
private theorem box17606_10_gram43_checked : box17606_10_gram43.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram43_run (by decide +kernel)

def box17606_10_gram39 : Tree 12 := .split 7 0x425395436052853282b194605310 1 5 (185444990900470) box17606_10_gram40 box17606_10_gram43
private theorem box17606_10_gram39_checked : box17606_10_gram39.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box17606_10_gram39_run box17606_10_gram39_left_eq box17606_10_gram39_right_eq box17606_10_gram40_checked box17606_10_gram43_checked

private def box17606_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17606_10_gram38_right.bind (run row17606Orientation.signs 16 0x50424031432121b0421021b4b054425340626052b04240314321215053103210))).map Grid.toRows)
private def box17606_10_gram44_run0 : Option (Grid 12) := box17606_10_gram44_run0Rows.map Grid.ofRows
private theorem box17606_10_gram44_run0_eq : (box17606_10_gram38_right.bind (run row17606Orientation.signs 16 0x50424031432121b0421021b4b054425340626052b04240314321215053103210)) = box17606_10_gram44_run0 := by decide +kernel

private theorem box17606_10_gram44_run : box17606_10_gram38_right.bind (run row17606Orientation.signs 16 0x50424031432121b0421021b4b054425340626052b04240314321215053103210) = box17606_10_gram44_run0 :=
  box17606_10_gram44_run0_eq

def box17606_10_gram44 : Tree 12 := .close 16 0x50424031432121b0421021b4b054425340626052b04240314321215053103210
private theorem box17606_10_gram44_checked : box17606_10_gram44.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box17606_10_gram44_run (by decide +kernel)

def box17606_10_gram38 : Tree 12 := .split 34 0x2130321021b4b054425332105396634243212130321021544253403143212130321053b821544253b32143212130431032102154425121303210b1542154405221305310 0 5 (185444990900470) box17606_10_gram39 box17606_10_gram44
private theorem box17606_10_gram38_checked : box17606_10_gram38.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram38_run box17606_10_gram38_left_eq box17606_10_gram38_right_eq box17606_10_gram39_checked box17606_10_gram44_checked

def box17606_10_gram32 : Tree 12 := .split 0 0x0 1 5 (163038303686166) box17606_10_gram33 box17606_10_gram38
private theorem box17606_10_gram32_checked : box17606_10_gram32.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram32_run box17606_10_gram32_left_eq box17606_10_gram32_right_eq box17606_10_gram33_checked box17606_10_gram38_checked

def box17606_10_gram22 : Tree 12 := .split 0 0x0 0 5 (163038303686166) box17606_10_gram23 box17606_10_gram32
private theorem box17606_10_gram22_checked : box17606_10_gram22.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram22_run box17606_10_gram22_left_eq box17606_10_gram22_right_eq box17606_10_gram23_checked box17606_10_gram32_checked

def box17606_10_gram16 : Tree 12 := .split 0 0x0 1 5 (118224929257558) box17606_10_gram17 box17606_10_gram22
theorem box17606_10_gram16_checked : box17606_10_gram16.checkToFrom row17606Orientation.signs (fun _ => false) box17606_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box17606_10_gram16_run box17606_10_gram16_left_eq box17606_10_gram16_right_eq box17606_10_gram17_checked box17606_10_gram22_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
