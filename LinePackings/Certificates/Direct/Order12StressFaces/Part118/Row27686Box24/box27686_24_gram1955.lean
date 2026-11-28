module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1917_right.bind (run row27686Orientation.signs 11 0x21303210a27321303210213032102130321032717531))).map Grid.toRows)
private def box27686_24_gram1955_run0 : Option (Grid 12) := box27686_24_gram1955_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1955_run0_eq : (box27686_24_gram1917_right.bind (run row27686Orientation.signs 11 0x21303210a27321303210213032102130321032717531)) = box27686_24_gram1955_run0 := by decide +kernel

private theorem box27686_24_gram1955_run : box27686_24_gram1917_right.bind (run row27686Orientation.signs 11 0x21303210a27321303210213032102130321032717531) = box27686_24_gram1955_run0 :=
  box27686_24_gram1955_run0_eq

private def box27686_24_gram1955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1955_run0 0 0 1 7 (-94769787918477) false).map Grid.toRows)
private def box27686_24_gram1955_left : Option (Grid 12) := box27686_24_gram1955_leftRows.map Grid.ofRows
private theorem box27686_24_gram1955_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1955_run0 0 0 1 7 (-94769787918477) false = box27686_24_gram1955_left := by decide +kernel

private def box27686_24_gram1955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1955_run0 0 0 1 7 (-94769787918477) true).map Grid.toRows)
private def box27686_24_gram1955_right : Option (Grid 12) := box27686_24_gram1955_rightRows.map Grid.ofRows
private theorem box27686_24_gram1955_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1955_run0 0 0 1 7 (-94769787918477) true = box27686_24_gram1955_right := by decide +kernel

private def box27686_24_gram1956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1955_left.bind (run row27686Orientation.signs 2 0xa7517531))).map Grid.toRows)
private def box27686_24_gram1956_run0 : Option (Grid 12) := box27686_24_gram1956_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1956_run0_eq : (box27686_24_gram1955_left.bind (run row27686Orientation.signs 2 0xa7517531)) = box27686_24_gram1956_run0 := by decide +kernel

private theorem box27686_24_gram1956_run : box27686_24_gram1955_left.bind (run row27686Orientation.signs 2 0xa7517531) = box27686_24_gram1956_run0 :=
  box27686_24_gram1956_run0_eq

def box27686_24_gram1956 : Tree 12 := .close 2 0xa7517531
private theorem box27686_24_gram1956_checked : box27686_24_gram1956.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1955_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1956_run (by decide +kernel)

private def box27686_24_gram1957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1955_right.bind (run row27686Orientation.signs 13 0xa17575a1a17575a1a1759541543198308073507375a143717031))).map Grid.toRows)
private def box27686_24_gram1957_run0 : Option (Grid 12) := box27686_24_gram1957_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1957_run0_eq : (box27686_24_gram1955_right.bind (run row27686Orientation.signs 13 0xa17575a1a17575a1a1759541543198308073507375a143717031)) = box27686_24_gram1957_run0 := by decide +kernel

private theorem box27686_24_gram1957_run : box27686_24_gram1955_right.bind (run row27686Orientation.signs 13 0xa17575a1a17575a1a1759541543198308073507375a143717031) = box27686_24_gram1957_run0 :=
  box27686_24_gram1957_run0_eq

private def box27686_24_gram1957_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1957_run0 0 0 1 10 (132488870004771) false).map Grid.toRows)
private def box27686_24_gram1957_left : Option (Grid 12) := box27686_24_gram1957_leftRows.map Grid.ofRows
private theorem box27686_24_gram1957_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1957_run0 0 0 1 10 (132488870004771) false = box27686_24_gram1957_left := by decide +kernel

private def box27686_24_gram1957_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1957_run0 0 0 1 10 (132488870004771) true).map Grid.toRows)
private def box27686_24_gram1957_right : Option (Grid 12) := box27686_24_gram1957_rightRows.map Grid.ofRows
private theorem box27686_24_gram1957_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1957_run0 0 0 1 10 (132488870004771) true = box27686_24_gram1957_right := by decide +kernel

private def box27686_24_gram1958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1957_left.bind (run row27686Orientation.signs 22 0x807387a0807387a0807387a08073403187a39753a35173514351a0515031a3755471537175a1a471a2717051))).map Grid.toRows)
private def box27686_24_gram1958_run0 : Option (Grid 12) := box27686_24_gram1958_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1958_run0_eq : (box27686_24_gram1957_left.bind (run row27686Orientation.signs 22 0x807387a0807387a0807387a08073403187a39753a35173514351a0515031a3755471537175a1a471a2717051)) = box27686_24_gram1958_run0 := by decide +kernel

private theorem box27686_24_gram1958_run : box27686_24_gram1957_left.bind (run row27686Orientation.signs 22 0x807387a0807387a0807387a08073403187a39753a35173514351a0515031a3755471537175a1a471a2717051) = box27686_24_gram1958_run0 :=
  box27686_24_gram1958_run0_eq

private def box27686_24_gram1958_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1958_run0 0 0 3 7 (101631831929256) false).map Grid.toRows)
private def box27686_24_gram1958_left : Option (Grid 12) := box27686_24_gram1958_leftRows.map Grid.ofRows
private theorem box27686_24_gram1958_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1958_run0 0 0 3 7 (101631831929256) false = box27686_24_gram1958_left := by decide +kernel

private def box27686_24_gram1958_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1958_run0 0 0 3 7 (101631831929256) true).map Grid.toRows)
private def box27686_24_gram1958_right : Option (Grid 12) := box27686_24_gram1958_rightRows.map Grid.ofRows
private theorem box27686_24_gram1958_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1958_run0 0 0 3 7 (101631831929256) true = box27686_24_gram1958_right := by decide +kernel

private def box27686_24_gram1959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1958_left.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a9409840954061a582738073765395718741a62187a084a08490632061a58073a621602187a084a0a980a07380736152a351503187a09740a3755273917380735371703187a0))).map Grid.toRows)
private def box27686_24_gram1959_run0 : Option (Grid 12) := box27686_24_gram1959_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1959_run0_eq : (box27686_24_gram1958_left.bind (run row27686Orientation.signs 32 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a9409840954061a582738073765395718741a62187a084a08490632061a58073a621602187a084a0a980a07380736152a351503187a09740a3755273917380735371703187a0)) = box27686_24_gram1959_run0 := by decide +kernel

private def box27686_24_gram1959_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1959_run0.bind (run row27686Orientation.signs 27 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a94098409540))).map Grid.toRows)
private def box27686_24_gram1959_run32 : Option (Grid 12) := box27686_24_gram1959_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1959_run32_eq : (box27686_24_gram1959_run0.bind (run row27686Orientation.signs 27 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a94098409540)) = box27686_24_gram1959_run32 := by decide +kernel

private theorem box27686_24_gram1959_run : box27686_24_gram1958_left.bind (run row27686Orientation.signs 59 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a9409840954061a582738073765395718741a62187a084a08490632061a58073a621602187a084a0a980a07380736152a351503187a09740a3755273917380735371703187a0) = box27686_24_gram1959_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a9409840954061a582738073765395718741a62187a084a08490632061a58073a621602187a084a0a980a07380736152a351503187a09740a3755273917380735371703187a0 box27686_24_gram1959_run0_eq (box27686_24_gram1959_run32_eq)

def box27686_24_gram1959 : Tree 12 := .close 59 0x98b69675978395718621762187a0984086b996b896a561759783827380738741a6218621762187a084a082a08490a980a9409840954061a582738073765395718741a62187a084a08490632061a58073a621602187a084a0a980a07380736152a351503187a09740a3755273917380735371703187a0
private theorem box27686_24_gram1959_checked : box27686_24_gram1959.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1958_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1959_run (by decide +kernel)

private def box27686_24_gram1960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1958_right.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_24_gram1960_run0 : Option (Grid 12) := box27686_24_gram1960_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1960_run0_eq : (box27686_24_gram1958_right.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_24_gram1960_run0 := by decide +kernel

private theorem box27686_24_gram1960_run : box27686_24_gram1958_right.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_24_gram1960_run0 :=
  box27686_24_gram1960_run0_eq

def box27686_24_gram1960 : Tree 12 := .close 2 0xa1757531
private theorem box27686_24_gram1960_checked : box27686_24_gram1960.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1958_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1960_run (by decide +kernel)

def box27686_24_gram1958 : Tree 12 := .split 22 0x807387a0807387a0807387a08073403187a39753a35173514351a0515031a3755471537175a1a471a2717051 3 7 (101631831929256) box27686_24_gram1959 box27686_24_gram1960
private theorem box27686_24_gram1958_checked : box27686_24_gram1958.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1957_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1958_run box27686_24_gram1958_left_eq box27686_24_gram1958_right_eq box27686_24_gram1959_checked box27686_24_gram1960_checked

private def box27686_24_gram1961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1957_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451))).map Grid.toRows)
private def box27686_24_gram1961_run0 : Option (Grid 12) := box27686_24_gram1961_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1961_run0_eq : (box27686_24_gram1957_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451)) = box27686_24_gram1961_run0 := by decide +kernel

private theorem box27686_24_gram1961_run : box27686_24_gram1957_right.bind (run row27686Orientation.signs 7 0x41a771a5a475a17575a15471a451) = box27686_24_gram1961_run0 :=
  box27686_24_gram1961_run0_eq

def box27686_24_gram1961 : Tree 12 := .close 7 0x41a771a5a475a17575a15471a451
private theorem box27686_24_gram1961_checked : box27686_24_gram1961.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1957_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1961_run (by decide +kernel)

def box27686_24_gram1957 : Tree 12 := .split 13 0xa17575a1a17575a1a1759541543198308073507375a143717031 1 10 (132488870004771) box27686_24_gram1958 box27686_24_gram1961
private theorem box27686_24_gram1957_checked : box27686_24_gram1957.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1955_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1957_run box27686_24_gram1957_left_eq box27686_24_gram1957_right_eq box27686_24_gram1958_checked box27686_24_gram1961_checked

def box27686_24_gram1955 : Tree 12 := .split 11 0x21303210a27321303210213032102130321032717531 1 7 (-94769787918477) box27686_24_gram1956 box27686_24_gram1957
theorem box27686_24_gram1955_checked : box27686_24_gram1955.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1917_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1955_run box27686_24_gram1955_left_eq box27686_24_gram1955_right_eq box27686_24_gram1956_checked box27686_24_gram1957_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
