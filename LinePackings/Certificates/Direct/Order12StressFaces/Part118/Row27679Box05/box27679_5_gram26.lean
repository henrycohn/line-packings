module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box05.Bounds

/-! # Gram checks for row 27679 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_5_gram26_run : box27679_5_gram16_right.bind (run row27679Orientation.signs 0 0x0) = box27679_5_gram16_right :=
  run_from_zero row27679Orientation.signs 0 box27679_5_gram16_right

private def box27679_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram16_right 0 0 3 4 (145441184225994) false).map Grid.toRows)
private def box27679_5_gram26_left : Option (Grid 12) := box27679_5_gram26_leftRows.map Grid.ofRows
private theorem box27679_5_gram26_left_eq : splitChild? row27679Orientation.signs box27679_5_gram16_right 0 0 3 4 (145441184225994) false = box27679_5_gram26_left := by decide +kernel

private def box27679_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram16_right 0 0 3 4 (145441184225994) true).map Grid.toRows)
private def box27679_5_gram26_right : Option (Grid 12) := box27679_5_gram26_rightRows.map Grid.ofRows
private theorem box27679_5_gram26_right_eq : splitChild? row27679Orientation.signs box27679_5_gram16_right 0 0 3 4 (145441184225994) true = box27679_5_gram26_right := by decide +kernel

private def box27679_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram26_left.bind (run row27679Orientation.signs 3 0x754154314031))).map Grid.toRows)
private def box27679_5_gram27_run0 : Option (Grid 12) := box27679_5_gram27_run0Rows.map Grid.ofRows
private theorem box27679_5_gram27_run0_eq : (box27679_5_gram26_left.bind (run row27679Orientation.signs 3 0x754154314031)) = box27679_5_gram27_run0 := by decide +kernel

private theorem box27679_5_gram27_run : box27679_5_gram26_left.bind (run row27679Orientation.signs 3 0x754154314031) = box27679_5_gram27_run0 :=
  box27679_5_gram27_run0_eq

private def box27679_5_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram27_run0 0 0 1 7 (-110894952748348) false).map Grid.toRows)
private def box27679_5_gram27_left : Option (Grid 12) := box27679_5_gram27_leftRows.map Grid.ofRows
private theorem box27679_5_gram27_left_eq : splitChild? row27679Orientation.signs box27679_5_gram27_run0 0 0 1 7 (-110894952748348) false = box27679_5_gram27_left := by decide +kernel

private def box27679_5_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram27_run0 0 0 1 7 (-110894952748348) true).map Grid.toRows)
private def box27679_5_gram27_right : Option (Grid 12) := box27679_5_gram27_rightRows.map Grid.ofRows
private theorem box27679_5_gram27_right_eq : splitChild? row27679Orientation.signs box27679_5_gram27_run0 0 0 1 7 (-110894952748348) true = box27679_5_gram27_right := by decide +kernel

private def box27679_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram27_left.bind (run row27679Orientation.signs 20 0xa821a38782735341a821213032108273974021303210213032102173547182713271754173417041))).map Grid.toRows)
private def box27679_5_gram28_run0 : Option (Grid 12) := box27679_5_gram28_run0Rows.map Grid.ofRows
private theorem box27679_5_gram28_run0_eq : (box27679_5_gram27_left.bind (run row27679Orientation.signs 20 0xa821a38782735341a821213032108273974021303210213032102173547182713271754173417041)) = box27679_5_gram28_run0 := by decide +kernel

private theorem box27679_5_gram28_run : box27679_5_gram27_left.bind (run row27679Orientation.signs 20 0xa821a38782735341a821213032108273974021303210213032102173547182713271754173417041) = box27679_5_gram28_run0 :=
  box27679_5_gram28_run0_eq

private def box27679_5_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram28_run0 0 0 3 4 (135347298500308) false).map Grid.toRows)
private def box27679_5_gram28_left : Option (Grid 12) := box27679_5_gram28_leftRows.map Grid.ofRows
private theorem box27679_5_gram28_left_eq : splitChild? row27679Orientation.signs box27679_5_gram28_run0 0 0 3 4 (135347298500308) false = box27679_5_gram28_left := by decide +kernel

private def box27679_5_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram28_run0 0 0 3 4 (135347298500308) true).map Grid.toRows)
private def box27679_5_gram28_right : Option (Grid 12) := box27679_5_gram28_rightRows.map Grid.ofRows
private theorem box27679_5_gram28_right_eq : splitChild? row27679Orientation.signs box27679_5_gram28_run0 0 0 3 4 (135347298500308) true = box27679_5_gram28_right := by decide +kernel

private def box27679_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram28_left.bind (run row27679Orientation.signs 12 0xa175a17475a3a453547153a7a397a3877563754173415431))).map Grid.toRows)
private def box27679_5_gram29_run0 : Option (Grid 12) := box27679_5_gram29_run0Rows.map Grid.ofRows
private theorem box27679_5_gram29_run0_eq : (box27679_5_gram28_left.bind (run row27679Orientation.signs 12 0xa175a17475a3a453547153a7a397a3877563754173415431)) = box27679_5_gram29_run0 := by decide +kernel

private theorem box27679_5_gram29_run : box27679_5_gram28_left.bind (run row27679Orientation.signs 12 0xa175a17475a3a453547153a7a397a3877563754173415431) = box27679_5_gram29_run0 :=
  box27679_5_gram29_run0_eq

def box27679_5_gram29 : Tree 12 := .close 12 0xa175a17475a3a453547153a7a397a3877563754173415431
private theorem box27679_5_gram29_checked : box27679_5_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram28_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram29_run (by decide +kernel)

private def box27679_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram28_right.bind (run row27679Orientation.signs 32 0xb0a4b084a084a854b054a05454a3b083a073a453b5435081a4715471537185a7a397a387a175b084a17475a3a4535471a821974085402130a397a387a47382738073756332717341704150414031))).map Grid.toRows)
private def box27679_5_gram30_run0 : Option (Grid 12) := box27679_5_gram30_run0Rows.map Grid.ofRows
private theorem box27679_5_gram30_run0_eq : (box27679_5_gram28_right.bind (run row27679Orientation.signs 32 0xb0a4b084a084a854b054a05454a3b083a073a453b5435081a4715471537185a7a397a387a175b084a17475a3a4535471a821974085402130a397a387a47382738073756332717341704150414031)) = box27679_5_gram30_run0 := by decide +kernel

private def box27679_5_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram30_run0.bind (run row27679Orientation.signs 7 0xb0a4b084a084a854b054a05454a3))).map Grid.toRows)
private def box27679_5_gram30_run32 : Option (Grid 12) := box27679_5_gram30_run32Rows.map Grid.ofRows
private theorem box27679_5_gram30_run32_eq : (box27679_5_gram30_run0.bind (run row27679Orientation.signs 7 0xb0a4b084a084a854b054a05454a3)) = box27679_5_gram30_run32 := by decide +kernel

private theorem box27679_5_gram30_run : box27679_5_gram28_right.bind (run row27679Orientation.signs 39 0xb0a4b084a084a854b054a05454a3b083a073a453b5435081a4715471537185a7a397a387a175b084a17475a3a4535471a821974085402130a397a387a47382738073756332717341704150414031) = box27679_5_gram30_run32 :=
  run_from_eq row27679Orientation.signs 32 7 0xb0a4b084a084a854b054a05454a3b083a073a453b5435081a4715471537185a7a397a387a175b084a17475a3a4535471a821974085402130a397a387a47382738073756332717341704150414031 box27679_5_gram30_run0_eq (box27679_5_gram30_run32_eq)

def box27679_5_gram30 : Tree 12 := .close 39 0xb0a4b084a084a854b054a05454a3b083a073a453b5435081a4715471537185a7a397a387a175b084a17475a3a4535471a821974085402130a397a387a47382738073756332717341704150414031
private theorem box27679_5_gram30_checked : box27679_5_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram28_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram30_run (by decide +kernel)

def box27679_5_gram28 : Tree 12 := .split 20 0xa821a38782735341a821213032108273974021303210213032102173547182713271754173417041 3 4 (135347298500308) box27679_5_gram29 box27679_5_gram30
private theorem box27679_5_gram28_checked : box27679_5_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram27_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram28_run box27679_5_gram28_left_eq box27679_5_gram28_right_eq box27679_5_gram29_checked box27679_5_gram30_checked

private def box27679_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram27_right.bind (run row27679Orientation.signs 6 0x321070312130547132717341))).map Grid.toRows)
private def box27679_5_gram31_run0 : Option (Grid 12) := box27679_5_gram31_run0Rows.map Grid.ofRows
private theorem box27679_5_gram31_run0_eq : (box27679_5_gram27_right.bind (run row27679Orientation.signs 6 0x321070312130547132717341)) = box27679_5_gram31_run0 := by decide +kernel

private theorem box27679_5_gram31_run : box27679_5_gram27_right.bind (run row27679Orientation.signs 6 0x321070312130547132717341) = box27679_5_gram31_run0 :=
  box27679_5_gram31_run0_eq

private def box27679_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram31_run0 0 0 3 4 (135347298500308) false).map Grid.toRows)
private def box27679_5_gram31_left : Option (Grid 12) := box27679_5_gram31_leftRows.map Grid.ofRows
private theorem box27679_5_gram31_left_eq : splitChild? row27679Orientation.signs box27679_5_gram31_run0 0 0 3 4 (135347298500308) false = box27679_5_gram31_left := by decide +kernel

private def box27679_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram31_run0 0 0 3 4 (135347298500308) true).map Grid.toRows)
private def box27679_5_gram31_right : Option (Grid 12) := box27679_5_gram31_rightRows.map Grid.ofRows
private theorem box27679_5_gram31_right_eq : splitChild? row27679Orientation.signs box27679_5_gram31_run0 0 0 3 4 (135347298500308) true = box27679_5_gram31_right := by decide +kernel

private def box27679_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram31_left.bind (run row27679Orientation.signs 32 0xa18771a5a175a174a85475a38193a45398438543548184715341a49085a7a897a397a097a387a08781939873547197417031a82198402130321082732173807375639843914390433271754173415341704154314031))).map Grid.toRows)
private def box27679_5_gram32_run0 : Option (Grid 12) := box27679_5_gram32_run0Rows.map Grid.ofRows
private theorem box27679_5_gram32_run0_eq : (box27679_5_gram31_left.bind (run row27679Orientation.signs 32 0xa18771a5a175a174a85475a38193a45398438543548184715341a49085a7a897a397a097a387a08781939873547197417031a82198402130321082732173807375639843914390433271754173415341704154314031)) = box27679_5_gram32_run0 := by decide +kernel

private def box27679_5_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram32_run0.bind (run row27679Orientation.signs 11 0xa18771a5a175a174a85475a38193a453984385435481))).map Grid.toRows)
private def box27679_5_gram32_run32 : Option (Grid 12) := box27679_5_gram32_run32Rows.map Grid.ofRows
private theorem box27679_5_gram32_run32_eq : (box27679_5_gram32_run0.bind (run row27679Orientation.signs 11 0xa18771a5a175a174a85475a38193a453984385435481)) = box27679_5_gram32_run32 := by decide +kernel

private theorem box27679_5_gram32_run : box27679_5_gram31_left.bind (run row27679Orientation.signs 43 0xa18771a5a175a174a85475a38193a45398438543548184715341a49085a7a897a397a097a387a08781939873547197417031a82198402130321082732173807375639843914390433271754173415341704154314031) = box27679_5_gram32_run32 :=
  run_from_eq row27679Orientation.signs 32 11 0xa18771a5a175a174a85475a38193a45398438543548184715341a49085a7a897a397a097a387a08781939873547197417031a82198402130321082732173807375639843914390433271754173415341704154314031 box27679_5_gram32_run0_eq (box27679_5_gram32_run32_eq)

def box27679_5_gram32 : Tree 12 := .close 43 0xa18771a5a175a174a85475a38193a45398438543548184715341a49085a7a897a397a097a387a08781939873547197417031a82198402130321082732173807375639843914390433271754173415341704154314031
private theorem box27679_5_gram32_checked : box27679_5_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram32_run (by decide +kernel)

private def box27679_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram31_right.bind (run row27679Orientation.signs 32 0xa38773a5a37575a3a3715371a851a34185a7a187a475a175a17475a3a453547175baa387a473b543b781b398a897a397a387b184b19381939873987184715471974081737563984391439043734170414031))).map Grid.toRows)
private def box27679_5_gram33_run0 : Option (Grid 12) := box27679_5_gram33_run0Rows.map Grid.ofRows
private theorem box27679_5_gram33_run0_eq : (box27679_5_gram31_right.bind (run row27679Orientation.signs 32 0xa38773a5a37575a3a3715371a851a34185a7a187a475a175a17475a3a453547175baa387a473b543b781b398a897a397a387b184b19381939873987184715471974081737563984391439043734170414031)) = box27679_5_gram33_run0 := by decide +kernel

private def box27679_5_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram33_run0.bind (run row27679Orientation.signs 9 0xa38773a5a37575a3a3715371a851a34185a7))).map Grid.toRows)
private def box27679_5_gram33_run32 : Option (Grid 12) := box27679_5_gram33_run32Rows.map Grid.ofRows
private theorem box27679_5_gram33_run32_eq : (box27679_5_gram33_run0.bind (run row27679Orientation.signs 9 0xa38773a5a37575a3a3715371a851a34185a7)) = box27679_5_gram33_run32 := by decide +kernel

private theorem box27679_5_gram33_run : box27679_5_gram31_right.bind (run row27679Orientation.signs 41 0xa38773a5a37575a3a3715371a851a34185a7a187a475a175a17475a3a453547175baa387a473b543b781b398a897a397a387b184b19381939873987184715471974081737563984391439043734170414031) = box27679_5_gram33_run32 :=
  run_from_eq row27679Orientation.signs 32 9 0xa38773a5a37575a3a3715371a851a34185a7a187a475a175a17475a3a453547175baa387a473b543b781b398a897a397a387b184b19381939873987184715471974081737563984391439043734170414031 box27679_5_gram33_run0_eq (box27679_5_gram33_run32_eq)

def box27679_5_gram33 : Tree 12 := .close 41 0xa38773a5a37575a3a3715371a851a34185a7a187a475a175a17475a3a453547175baa387a473b543b781b398a897a397a387b184b19381939873987184715471974081737563984391439043734170414031
private theorem box27679_5_gram33_checked : box27679_5_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram33_run (by decide +kernel)

def box27679_5_gram31 : Tree 12 := .split 6 0x321070312130547132717341 3 4 (135347298500308) box27679_5_gram32 box27679_5_gram33
private theorem box27679_5_gram31_checked : box27679_5_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram27_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram31_run box27679_5_gram31_left_eq box27679_5_gram31_right_eq box27679_5_gram32_checked box27679_5_gram33_checked

def box27679_5_gram27 : Tree 12 := .split 3 0x754154314031 1 7 (-110894952748348) box27679_5_gram28 box27679_5_gram31
private theorem box27679_5_gram27_checked : box27679_5_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram26_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram27_run box27679_5_gram27_left_eq box27679_5_gram27_right_eq box27679_5_gram28_checked box27679_5_gram31_checked

private def box27679_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram26_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_5_gram34_run0 : Option (Grid 12) := box27679_5_gram34_run0Rows.map Grid.ofRows
private theorem box27679_5_gram34_run0_eq : (box27679_5_gram26_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_5_gram34_run0 := by decide +kernel

private theorem box27679_5_gram34_run : box27679_5_gram26_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_5_gram34_run0 :=
  box27679_5_gram34_run0_eq

private def box27679_5_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram34_run0 0 0 1 7 (-110894952748348) false).map Grid.toRows)
private def box27679_5_gram34_left : Option (Grid 12) := box27679_5_gram34_leftRows.map Grid.ofRows
private theorem box27679_5_gram34_left_eq : splitChild? row27679Orientation.signs box27679_5_gram34_run0 0 0 1 7 (-110894952748348) false = box27679_5_gram34_left := by decide +kernel

private def box27679_5_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram34_run0 0 0 1 7 (-110894952748348) true).map Grid.toRows)
private def box27679_5_gram34_right : Option (Grid 12) := box27679_5_gram34_rightRows.map Grid.ofRows
private theorem box27679_5_gram34_right_eq : splitChild? row27679Orientation.signs box27679_5_gram34_run0 0 0 1 7 (-110894952748348) true = box27679_5_gram34_right := by decide +kernel

private def box27679_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram34_left.bind (run row27679Orientation.signs 2 0x76537531))).map Grid.toRows)
private def box27679_5_gram35_run0 : Option (Grid 12) := box27679_5_gram35_run0Rows.map Grid.ofRows
private theorem box27679_5_gram35_run0_eq : (box27679_5_gram34_left.bind (run row27679Orientation.signs 2 0x76537531)) = box27679_5_gram35_run0 := by decide +kernel

private theorem box27679_5_gram35_run : box27679_5_gram34_left.bind (run row27679Orientation.signs 2 0x76537531) = box27679_5_gram35_run0 :=
  box27679_5_gram35_run0_eq

private def box27679_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram35_run0 0 0 3 4 (155535069951680) false).map Grid.toRows)
private def box27679_5_gram35_left : Option (Grid 12) := box27679_5_gram35_leftRows.map Grid.ofRows
private theorem box27679_5_gram35_left_eq : splitChild? row27679Orientation.signs box27679_5_gram35_run0 0 0 3 4 (155535069951680) false = box27679_5_gram35_left := by decide +kernel

private def box27679_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram35_run0 0 0 3 4 (155535069951680) true).map Grid.toRows)
private def box27679_5_gram35_right : Option (Grid 12) := box27679_5_gram35_rightRows.map Grid.ofRows
private theorem box27679_5_gram35_right_eq : splitChild? row27679Orientation.signs box27679_5_gram35_run0 0 0 3 4 (155535069951680) true = box27679_5_gram35_right := by decide +kernel

private def box27679_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram35_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3a453547153415041b490b54075baa387b084b54350435471b49075baa897a397b084b793b543547198409740b083807375639043804375417341704154314031))).map Grid.toRows)
private def box27679_5_gram36_run0 : Option (Grid 12) := box27679_5_gram36_run0Rows.map Grid.ofRows
private theorem box27679_5_gram36_run0_eq : (box27679_5_gram35_left.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3a453547153415041b490b54075baa387b084b54350435471b49075baa897a397b084b793b543547198409740b083807375639043804375417341704154314031)) = box27679_5_gram36_run0 := by decide +kernel

private def box27679_5_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram36_run0.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3))).map Grid.toRows)
private def box27679_5_gram36_run32 : Option (Grid 12) := box27679_5_gram36_run32Rows.map Grid.ofRows
private theorem box27679_5_gram36_run32_eq : (box27679_5_gram36_run0.bind (run row27679Orientation.signs 32 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3)) = box27679_5_gram36_run32 := by decide +kernel

private def box27679_5_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram36_run32.bind (run row27679Orientation.signs 16 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375))).map Grid.toRows)
private def box27679_5_gram36_run64 : Option (Grid 12) := box27679_5_gram36_run64Rows.map Grid.ofRows
private theorem box27679_5_gram36_run64_eq : (box27679_5_gram36_run32.bind (run row27679Orientation.signs 16 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375)) = box27679_5_gram36_run64 := by decide +kernel

private theorem box27679_5_gram36_run : box27679_5_gram35_left.bind (run row27679Orientation.signs 80 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3a453547153415041b490b54075baa387b084b54350435471b49075baa897a397b084b793b543547198409740b083807375639043804375417341704154314031) = box27679_5_gram36_run64 :=
  run_from_eq row27679Orientation.signs 32 48 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3a453547153415041b490b54075baa387b084b54350435471b49075baa897a397b084b793b543547198409740b083807375639043804375417341704154314031 box27679_5_gram36_run0_eq (run_from_eq row27679Orientation.signs 32 16 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3 box27679_5_gram36_run32_eq (box27679_5_gram36_run64_eq))

def box27679_5_gram36 : Tree 12 := .close 80 0x40a5a475a0b4b0845074b05475a3a073a4715471537175415431b490a387a375a175b084a174a854a354b054a05475a3a453a4715471754153415431b49075baa387a175a854a354b054a453a4715471b540854075ba85a7a175b084a17475a3a453547153415041b490b54075baa387b084b54350435471b49075baa897a397b084b793b543547198409740b083807375639043804375417341704154314031
private theorem box27679_5_gram36_checked : box27679_5_gram36.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram35_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram36_run (by decide +kernel)

private def box27679_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram35_right.bind (run row27679Orientation.signs 32 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397b0842174b543763254718271b490427075ba4297b084b1938193b5435471b790b4909270327097409140b384b084b08398439143904380437341704154314031))).map Grid.toRows)
private def box27679_5_gram37_run0 : Option (Grid 12) := box27679_5_gram37_run0Rows.map Grid.ofRows
private theorem box27679_5_gram37_run0_eq : (box27679_5_gram35_right.bind (run row27679Orientation.signs 32 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397b0842174b543763254718271b490427075ba4297b084b1938193b5435471b790b4909270327097409140b384b084b08398439143904380437341704154314031)) = box27679_5_gram37_run0 := by decide +kernel

private def box27679_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram37_run0.bind (run row27679Orientation.signs 15 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397))).map Grid.toRows)
private def box27679_5_gram37_run32 : Option (Grid 12) := box27679_5_gram37_run32Rows.map Grid.ofRows
private theorem box27679_5_gram37_run32_eq : (box27679_5_gram37_run0.bind (run row27679Orientation.signs 15 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397)) = box27679_5_gram37_run32 := by decide +kernel

private theorem box27679_5_gram37_run : box27679_5_gram35_right.bind (run row27679Orientation.signs 47 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397b0842174b543763254718271b490427075ba4297b084b1938193b5435471b790b4909270327097409140b384b084b08398439143904380437341704154314031) = box27679_5_gram37_run32 :=
  run_from_eq row27679Orientation.signs 32 15 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397b0842174b543763254718271b490427075ba4297b084b1938193b5435471b790b4909270327097409140b384b084b08398439143904380437341704154314031 box27679_5_gram37_run0_eq (box27679_5_gram37_run32_eq)

private def box27679_5_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram37_run32 0 0 1 7 (-116001141554496) false).map Grid.toRows)
private def box27679_5_gram37_left : Option (Grid 12) := box27679_5_gram37_leftRows.map Grid.ofRows
private theorem box27679_5_gram37_left_eq : splitChild? row27679Orientation.signs box27679_5_gram37_run32 0 0 1 7 (-116001141554496) false = box27679_5_gram37_left := by decide +kernel

private def box27679_5_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram37_run32 0 0 1 7 (-116001141554496) true).map Grid.toRows)
private def box27679_5_gram37_right : Option (Grid 12) := box27679_5_gram37_rightRows.map Grid.ofRows
private theorem box27679_5_gram37_right_eq : splitChild? row27679Orientation.signs box27679_5_gram37_run32 0 0 1 7 (-116001141554496) true = box27679_5_gram37_right := by decide +kernel

private def box27679_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram37_left.bind (run row27679Orientation.signs 32 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365a673756376537632957154715371a821b54075baa3976397a38775962174b79376329871957150417531427032709740b5406397547182713271734170417531))).map Grid.toRows)
private def box27679_5_gram38_run0 : Option (Grid 12) := box27679_5_gram38_run0Rows.map Grid.ofRows
private theorem box27679_5_gram38_run0_eq : (box27679_5_gram37_left.bind (run row27679Orientation.signs 32 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365a673756376537632957154715371a821b54075baa3976397a38775962174b79376329871957150417531427032709740b5406397547182713271734170417531)) = box27679_5_gram38_run0 := by decide +kernel

private def box27679_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram38_run0.bind (run row27679Orientation.signs 32 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365))).map Grid.toRows)
private def box27679_5_gram38_run32 : Option (Grid 12) := box27679_5_gram38_run32Rows.map Grid.ofRows
private theorem box27679_5_gram38_run32_eq : (box27679_5_gram38_run0.bind (run row27679Orientation.signs 32 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365)) = box27679_5_gram38_run32 := by decide +kernel

private def box27679_5_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram38_run32.bind (run row27679Orientation.signs 2 0xa0b9b0a9))).map Grid.toRows)
private def box27679_5_gram38_run64 : Option (Grid 12) := box27679_5_gram38_run64Rows.map Grid.ofRows
private theorem box27679_5_gram38_run64_eq : (box27679_5_gram38_run32.bind (run row27679Orientation.signs 2 0xa0b9b0a9)) = box27679_5_gram38_run64 := by decide +kernel

private theorem box27679_5_gram38_run : box27679_5_gram37_left.bind (run row27679Orientation.signs 66 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365a673756376537632957154715371a821b54075baa3976397a38775962174b79376329871957150417531427032709740b5406397547182713271734170417531) = box27679_5_gram38_run64 :=
  run_from_eq row27679Orientation.signs 32 34 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365a673756376537632957154715371a821b54075baa3976397a38775962174b79376329871957150417531427032709740b5406397547182713271734170417531 box27679_5_gram38_run0_eq (run_from_eq row27679Orientation.signs 32 2 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365 box27679_5_gram38_run32_eq (box27679_5_gram38_run64_eq))

def box27679_5_gram38 : Tree 12 := .close 66 0xa0b9b0a9a9b8a965a065a854b083a673a473a0736073a65376536072763298b1b09195718571a4715471a051504175ba85a7b3a7b1a76397a3877596b7a5a375a175a365a673756376537632957154715371a821b54075baa3976397a38775962174b79376329871957150417531427032709740b5406397547182713271734170417531
private theorem box27679_5_gram38_checked : box27679_5_gram38.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram37_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram38_run (by decide +kernel)

private def box27679_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram37_right.bind (run row27679Orientation.signs 32 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174b7938273527375637632a13295717531a821b4909270427032709740b54075baa3976397a387b0842174b79382738073b5437632847154713271974173417041))).map Grid.toRows)
private def box27679_5_gram39_run0 : Option (Grid 12) := box27679_5_gram39_run0Rows.map Grid.ofRows
private theorem box27679_5_gram39_run0_eq : (box27679_5_gram37_right.bind (run row27679Orientation.signs 32 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174b7938273527375637632a13295717531a821b4909270427032709740b54075baa3976397a387b0842174b79382738073b5437632847154713271974173417041)) = box27679_5_gram39_run0 := by decide +kernel

private def box27679_5_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram39_run0.bind (run row27679Orientation.signs 32 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174))).map Grid.toRows)
private def box27679_5_gram39_run32 : Option (Grid 12) := box27679_5_gram39_run32Rows.map Grid.ofRows
private theorem box27679_5_gram39_run32_eq : (box27679_5_gram39_run0.bind (run row27679Orientation.signs 32 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174)) = box27679_5_gram39_run32 := by decide +kernel

private def box27679_5_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram39_run32.bind (run row27679Orientation.signs 14 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387))).map Grid.toRows)
private def box27679_5_gram39_run64 : Option (Grid 12) := box27679_5_gram39_run64Rows.map Grid.ofRows
private theorem box27679_5_gram39_run64_eq : (box27679_5_gram39_run32.bind (run row27679Orientation.signs 14 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387)) = box27679_5_gram39_run64 := by decide +kernel

private theorem box27679_5_gram39_run : box27679_5_gram37_right.bind (run row27679Orientation.signs 78 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174b7938273527375637632a13295717531a821b4909270427032709740b54075baa3976397a387b0842174b79382738073b5437632847154713271974173417041) = box27679_5_gram39_run64 :=
  run_from_eq row27679Orientation.signs 32 46 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174b7938273527375637632a13295717531a821b4909270427032709740b54075baa3976397a387b0842174b79382738073b5437632847154713271974173417041 box27679_5_gram39_run0_eq (run_from_eq row27679Orientation.signs 32 14 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174 box27679_5_gram39_run32_eq (box27679_5_gram39_run64_eq))

def box27679_5_gram39 : Tree 12 := .close 78 0xb174b7a3b1a2a352a152b291b7813251b341b490219053a7b1a7a387b28775965296b7a5a175a3659265b584b084a854b054a673a47352737653763275329571a471547153718521a321b49075ba85a7639775965296a175b0842174b7938273527375637632a13295717531a821b4909270427032709740b54075baa3976397a387b0842174b79382738073b5437632847154713271974173417041
private theorem box27679_5_gram39_checked : box27679_5_gram39.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram37_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram39_run (by decide +kernel)

def box27679_5_gram37 : Tree 12 := .split 47 0x504175ba6397b54376325471b49075ba6397b54376325471a82175ba6397b0842174b543763254718271b490427075ba4297b084b1938193b5435471b790b4909270327097409140b384b084b08398439143904380437341704154314031 1 7 (-116001141554496) box27679_5_gram38 box27679_5_gram39
private theorem box27679_5_gram37_checked : box27679_5_gram37.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram35_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram37_run box27679_5_gram37_left_eq box27679_5_gram37_right_eq box27679_5_gram38_checked box27679_5_gram39_checked

def box27679_5_gram35 : Tree 12 := .split 2 0x76537531 3 4 (155535069951680) box27679_5_gram36 box27679_5_gram37
private theorem box27679_5_gram35_checked : box27679_5_gram35.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram34_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram35_run box27679_5_gram35_left_eq box27679_5_gram35_right_eq box27679_5_gram36_checked box27679_5_gram37_checked

private def box27679_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram34_right.bind (run row27679Orientation.signs 1 0x5471))).map Grid.toRows)
private def box27679_5_gram40_run0 : Option (Grid 12) := box27679_5_gram40_run0Rows.map Grid.ofRows
private theorem box27679_5_gram40_run0_eq : (box27679_5_gram34_right.bind (run row27679Orientation.signs 1 0x5471)) = box27679_5_gram40_run0 := by decide +kernel

private theorem box27679_5_gram40_run : box27679_5_gram34_right.bind (run row27679Orientation.signs 1 0x5471) = box27679_5_gram40_run0 :=
  box27679_5_gram40_run0_eq

private def box27679_5_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram40_run0 0 0 3 4 (155535069951680) false).map Grid.toRows)
private def box27679_5_gram40_left : Option (Grid 12) := box27679_5_gram40_leftRows.map Grid.ofRows
private theorem box27679_5_gram40_left_eq : splitChild? row27679Orientation.signs box27679_5_gram40_run0 0 0 3 4 (155535069951680) false = box27679_5_gram40_left := by decide +kernel

private def box27679_5_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram40_run0 0 0 3 4 (155535069951680) true).map Grid.toRows)
private def box27679_5_gram40_right : Option (Grid 12) := box27679_5_gram40_rightRows.map Grid.ofRows
private theorem box27679_5_gram40_right_eq : splitChild? row27679Orientation.signs box27679_5_gram40_run0 0 0 3 4 (155535069951680) true = box27679_5_gram40_right := by decide +kernel

private def box27679_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram40_left.bind (run row27679Orientation.signs 15 0xa387a897a397217332709840974080739143904380437341704154314031))).map Grid.toRows)
private def box27679_5_gram41_run0 : Option (Grid 12) := box27679_5_gram41_run0Rows.map Grid.ofRows
private theorem box27679_5_gram41_run0_eq : (box27679_5_gram40_left.bind (run row27679Orientation.signs 15 0xa387a897a397217332709840974080739143904380437341704154314031)) = box27679_5_gram41_run0 := by decide +kernel

private theorem box27679_5_gram41_run : box27679_5_gram40_left.bind (run row27679Orientation.signs 15 0xa387a897a397217332709840974080739143904380437341704154314031) = box27679_5_gram41_run0 :=
  box27679_5_gram41_run0_eq

private def box27679_5_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram41_run0 0 0 1 7 (-105788763942200) false).map Grid.toRows)
private def box27679_5_gram41_left : Option (Grid 12) := box27679_5_gram41_leftRows.map Grid.ofRows
private theorem box27679_5_gram41_left_eq : splitChild? row27679Orientation.signs box27679_5_gram41_run0 0 0 1 7 (-105788763942200) false = box27679_5_gram41_left := by decide +kernel

private def box27679_5_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram41_run0 0 0 1 7 (-105788763942200) true).map Grid.toRows)
private def box27679_5_gram41_right : Option (Grid 12) := box27679_5_gram41_rightRows.map Grid.ofRows
private theorem box27679_5_gram41_right_eq : splitChild? row27679Orientation.signs box27679_5_gram41_run0 0 0 1 7 (-105788763942200) true = box27679_5_gram41_right := by decide +kernel

private def box27679_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram41_left.bind (run row27679Orientation.signs 32 0x327575a3a352a3715371a341a387a1875296a175a85475a3a45395718571a471847154715371753192703270974085a7a397a38775a381737563a1323271754173417041))).map Grid.toRows)
private def box27679_5_gram42_run0 : Option (Grid 12) := box27679_5_gram42_run0Rows.map Grid.ofRows
private theorem box27679_5_gram42_run0_eq : (box27679_5_gram41_left.bind (run row27679Orientation.signs 32 0x327575a3a352a3715371a341a387a1875296a175a85475a3a45395718571a471847154715371753192703270974085a7a397a38775a381737563a1323271754173417041)) = box27679_5_gram42_run0 := by decide +kernel

private def box27679_5_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram42_run0.bind (run row27679Orientation.signs 2 0x327575a3))).map Grid.toRows)
private def box27679_5_gram42_run32 : Option (Grid 12) := box27679_5_gram42_run32Rows.map Grid.ofRows
private theorem box27679_5_gram42_run32_eq : (box27679_5_gram42_run0.bind (run row27679Orientation.signs 2 0x327575a3)) = box27679_5_gram42_run32 := by decide +kernel

private theorem box27679_5_gram42_run : box27679_5_gram41_left.bind (run row27679Orientation.signs 34 0x327575a3a352a3715371a341a387a1875296a175a85475a3a45395718571a471847154715371753192703270974085a7a397a38775a381737563a1323271754173417041) = box27679_5_gram42_run32 :=
  run_from_eq row27679Orientation.signs 32 2 0x327575a3a352a3715371a341a387a1875296a175a85475a3a45395718571a471847154715371753192703270974085a7a397a38775a381737563a1323271754173417041 box27679_5_gram42_run0_eq (box27679_5_gram42_run32_eq)

def box27679_5_gram42 : Tree 12 := .close 34 0x327575a3a352a3715371a341a387a1875296a175a85475a3a45395718571a471847154715371753192703270974085a7a397a38775a381737563a1323271754173417041
private theorem box27679_5_gram42_checked : box27679_5_gram42.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram41_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram42_run (by decide +kernel)

private def box27679_5_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram41_right.bind (run row27679Orientation.signs 32 0xa152a287a1875296a17575a3527375637632a8719571a85185a7a8976397a387a18775a3987375637632a13298718531a821927032709740a397a387827381732173a1323271974173417041))).map Grid.toRows)
private def box27679_5_gram43_run0 : Option (Grid 12) := box27679_5_gram43_run0Rows.map Grid.ofRows
private theorem box27679_5_gram43_run0_eq : (box27679_5_gram41_right.bind (run row27679Orientation.signs 32 0xa152a287a1875296a17575a3527375637632a8719571a85185a7a8976397a387a18775a3987375637632a13298718531a821927032709740a397a387827381732173a1323271974173417041)) = box27679_5_gram43_run0 := by decide +kernel

private def box27679_5_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram43_run0.bind (run row27679Orientation.signs 6 0xa152a287a1875296a17575a3))).map Grid.toRows)
private def box27679_5_gram43_run32 : Option (Grid 12) := box27679_5_gram43_run32Rows.map Grid.ofRows
private theorem box27679_5_gram43_run32_eq : (box27679_5_gram43_run0.bind (run row27679Orientation.signs 6 0xa152a287a1875296a17575a3)) = box27679_5_gram43_run32 := by decide +kernel

private theorem box27679_5_gram43_run : box27679_5_gram41_right.bind (run row27679Orientation.signs 38 0xa152a287a1875296a17575a3527375637632a8719571a85185a7a8976397a387a18775a3987375637632a13298718531a821927032709740a397a387827381732173a1323271974173417041) = box27679_5_gram43_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0xa152a287a1875296a17575a3527375637632a8719571a85185a7a8976397a387a18775a3987375637632a13298718531a821927032709740a397a387827381732173a1323271974173417041 box27679_5_gram43_run0_eq (box27679_5_gram43_run32_eq)

def box27679_5_gram43 : Tree 12 := .close 38 0xa152a287a1875296a17575a3527375637632a8719571a85185a7a8976397a387a18775a3987375637632a13298718531a821927032709740a397a387827381732173a1323271974173417041
private theorem box27679_5_gram43_checked : box27679_5_gram43.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram41_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram43_run (by decide +kernel)

def box27679_5_gram41 : Tree 12 := .split 15 0xa387a897a397217332709840974080739143904380437341704154314031 1 7 (-105788763942200) box27679_5_gram42 box27679_5_gram43
private theorem box27679_5_gram41_checked : box27679_5_gram41.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram40_left = true :=
  Tree.checkToFrom_split_eq box27679_5_gram41_run box27679_5_gram41_left_eq box27679_5_gram41_right_eq box27679_5_gram42_checked box27679_5_gram43_checked

private def box27679_5_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram40_right.bind (run row27679Orientation.signs 32 0x75a375bab5435471b49075bab543547175baa387b084b54354715041b49075baa897b5439871547175baa397b5439741b79097409140b384b0848193b0839843914390438043734170414031))).map Grid.toRows)
private def box27679_5_gram44_run0 : Option (Grid 12) := box27679_5_gram44_run0Rows.map Grid.ofRows
private theorem box27679_5_gram44_run0_eq : (box27679_5_gram40_right.bind (run row27679Orientation.signs 32 0x75a375bab5435471b49075bab543547175baa387b084b54354715041b49075baa897b5439871547175baa397b5439741b79097409140b384b0848193b0839843914390438043734170414031)) = box27679_5_gram44_run0 := by decide +kernel

private def box27679_5_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram44_run0.bind (run row27679Orientation.signs 6 0x75a375bab5435471b49075ba))).map Grid.toRows)
private def box27679_5_gram44_run32 : Option (Grid 12) := box27679_5_gram44_run32Rows.map Grid.ofRows
private theorem box27679_5_gram44_run32_eq : (box27679_5_gram44_run0.bind (run row27679Orientation.signs 6 0x75a375bab5435471b49075ba)) = box27679_5_gram44_run32 := by decide +kernel

private theorem box27679_5_gram44_run : box27679_5_gram40_right.bind (run row27679Orientation.signs 38 0x75a375bab5435471b49075bab543547175baa387b084b54354715041b49075baa897b5439871547175baa397b5439741b79097409140b384b0848193b0839843914390438043734170414031) = box27679_5_gram44_run32 :=
  run_from_eq row27679Orientation.signs 32 6 0x75a375bab5435471b49075bab543547175baa387b084b54354715041b49075baa897b5439871547175baa397b5439741b79097409140b384b0848193b0839843914390438043734170414031 box27679_5_gram44_run0_eq (box27679_5_gram44_run32_eq)

private def box27679_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram44_run32 0 0 1 7 (-105788763942200) false).map Grid.toRows)
private def box27679_5_gram44_left : Option (Grid 12) := box27679_5_gram44_leftRows.map Grid.ofRows
private theorem box27679_5_gram44_left_eq : splitChild? row27679Orientation.signs box27679_5_gram44_run32 0 0 1 7 (-105788763942200) false = box27679_5_gram44_left := by decide +kernel

private def box27679_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_5_gram44_run32 0 0 1 7 (-105788763942200) true).map Grid.toRows)
private def box27679_5_gram44_right : Option (Grid 12) := box27679_5_gram44_rightRows.map Grid.ofRows
private theorem box27679_5_gram44_right_eq : splitChild? row27679Orientation.signs box27679_5_gram44_run32 0 0 1 7 (-105788763942200) true = box27679_5_gram44_right := by decide +kernel

private def box27679_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram44_left.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b0845273756376329571a821b490b54075ba6397b084b7938273217375637632a13254715041b490927032709740b540a387b08475a321738073847154718271974173417041))).map Grid.toRows)
private def box27679_5_gram45_run0 : Option (Grid 12) := box27679_5_gram45_run0Rows.map Grid.ofRows
private theorem box27679_5_gram45_run0_eq : (box27679_5_gram44_left.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b0845273756376329571a821b490b54075ba6397b084b7938273217375637632a13254715041b490927032709740b540a387b08475a321738073847154718271974173417041)) = box27679_5_gram45_run0 := by decide +kernel

private def box27679_5_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram45_run0.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b08452737563))).map Grid.toRows)
private def box27679_5_gram45_run32 : Option (Grid 12) := box27679_5_gram45_run32Rows.map Grid.ofRows
private theorem box27679_5_gram45_run32_eq : (box27679_5_gram45_run0.bind (run row27679Orientation.signs 32 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b08452737563)) = box27679_5_gram45_run32 := by decide +kernel

private def box27679_5_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram45_run32.bind (run row27679Orientation.signs 3 0x61b9b6a9b1a7))).map Grid.toRows)
private def box27679_5_gram45_run64 : Option (Grid 12) := box27679_5_gram45_run64Rows.map Grid.ofRows
private theorem box27679_5_gram45_run64_eq : (box27679_5_gram45_run32.bind (run row27679Orientation.signs 3 0x61b9b6a9b1a7)) = box27679_5_gram45_run64 := by decide +kernel

private theorem box27679_5_gram45_run : box27679_5_gram44_left.bind (run row27679Orientation.signs 67 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b0845273756376329571a821b490b54075ba6397b084b7938273217375637632a13254715041b490927032709740b540a387b08475a321738073847154718271974173417041) = box27679_5_gram45_run64 :=
  run_from_eq row27679Orientation.signs 32 35 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b0845273756376329571a821b490b54075ba6397b084b7938273217375637632a13254715041b490927032709740b540a387b08475a321738073847154718271974173417041 box27679_5_gram45_run0_eq (run_from_eq row27679Orientation.signs 32 3 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b08452737563 box27679_5_gram45_run32_eq (box27679_5_gram45_run64_eq))

def box27679_5_gram45 : Tree 12 := .close 67 0x61b9b6a9b1a7b796b7a5b6a561a5a9659765b58476a375a3a973a673a173a653a352a15276327532957185715471a321b49075ba85a76397a38775965296a175b0845273756376329571a821b490b54075ba6397b084b7938273217375637632a13254715041b490927032709740b540a387b08475a321738073847154718271974173417041
private theorem box27679_5_gram45_checked : box27679_5_gram45.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram44_left = true :=
  Tree.checkToFrom_close_eq box27679_5_gram45_run (by decide +kernel)

private def box27679_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_5_gram44_right.bind (run row27679Orientation.signs 29 0x327575a3a35253a7a38775965296a365a67376329571a821a3216397a17575a38273217375637632927032709740a397a3878173974173417041))).map Grid.toRows)
private def box27679_5_gram46_run0 : Option (Grid 12) := box27679_5_gram46_run0Rows.map Grid.ofRows
private theorem box27679_5_gram46_run0_eq : (box27679_5_gram44_right.bind (run row27679Orientation.signs 29 0x327575a3a35253a7a38775965296a365a67376329571a821a3216397a17575a38273217375637632927032709740a397a3878173974173417041)) = box27679_5_gram46_run0 := by decide +kernel

private theorem box27679_5_gram46_run : box27679_5_gram44_right.bind (run row27679Orientation.signs 29 0x327575a3a35253a7a38775965296a365a67376329571a821a3216397a17575a38273217375637632927032709740a397a3878173974173417041) = box27679_5_gram46_run0 :=
  box27679_5_gram46_run0_eq

def box27679_5_gram46 : Tree 12 := .close 29 0x327575a3a35253a7a38775965296a365a67376329571a821a3216397a17575a38273217375637632927032709740a397a3878173974173417041
private theorem box27679_5_gram46_checked : box27679_5_gram46.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram44_right = true :=
  Tree.checkToFrom_close_eq box27679_5_gram46_run (by decide +kernel)

def box27679_5_gram44 : Tree 12 := .split 38 0x75a375bab5435471b49075bab543547175baa387b084b54354715041b49075baa897b5439871547175baa397b5439741b79097409140b384b0848193b0839843914390438043734170414031 1 7 (-105788763942200) box27679_5_gram45 box27679_5_gram46
private theorem box27679_5_gram44_checked : box27679_5_gram44.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram40_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram44_run box27679_5_gram44_left_eq box27679_5_gram44_right_eq box27679_5_gram45_checked box27679_5_gram46_checked

def box27679_5_gram40 : Tree 12 := .split 1 0x5471 3 4 (155535069951680) box27679_5_gram41 box27679_5_gram44
private theorem box27679_5_gram40_checked : box27679_5_gram40.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram34_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram40_run box27679_5_gram40_left_eq box27679_5_gram40_right_eq box27679_5_gram41_checked box27679_5_gram44_checked

def box27679_5_gram34 : Tree 12 := .split 1 0xb384 1 7 (-110894952748348) box27679_5_gram35 box27679_5_gram40
private theorem box27679_5_gram34_checked : box27679_5_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram26_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram34_run box27679_5_gram34_left_eq box27679_5_gram34_right_eq box27679_5_gram35_checked box27679_5_gram40_checked

def box27679_5_gram26 : Tree 12 := .split 0 0x0 3 4 (145441184225994) box27679_5_gram27 box27679_5_gram34
theorem box27679_5_gram26_checked : box27679_5_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_5_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_5_gram26_run box27679_5_gram26_left_eq box27679_5_gram26_right_eq box27679_5_gram27_checked box27679_5_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
