module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box15.Bounds

/-! # Gram checks for row 29512 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29512_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram211_left.bind (run row29512Orientation.signs 4 0x6482874242808130))).map Grid.toRows)
private def box29512_15_gram212_run0 : Option (Grid 12) := box29512_15_gram212_run0Rows.map Grid.ofRows
private theorem box29512_15_gram212_run0_eq : (box29512_15_gram211_left.bind (run row29512Orientation.signs 4 0x6482874242808130)) = box29512_15_gram212_run0 := by decide +kernel

private theorem box29512_15_gram212_run : box29512_15_gram211_left.bind (run row29512Orientation.signs 4 0x6482874242808130) = box29512_15_gram212_run0 :=
  box29512_15_gram212_run0_eq

private def box29512_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram212_run0 0 0 4 8 (-63593088021572) false).map Grid.toRows)
private def box29512_15_gram212_left : Option (Grid 12) := box29512_15_gram212_leftRows.map Grid.ofRows
private theorem box29512_15_gram212_left_eq : splitChild? row29512Orientation.signs box29512_15_gram212_run0 0 0 4 8 (-63593088021572) false = box29512_15_gram212_left := by decide +kernel

private def box29512_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram212_run0 0 0 4 8 (-63593088021572) true).map Grid.toRows)
private def box29512_15_gram212_right : Option (Grid 12) := box29512_15_gram212_rightRows.map Grid.ofRows
private theorem box29512_15_gram212_right_eq : splitChild? row29512Orientation.signs box29512_15_gram212_run0 0 0 4 8 (-63593088021572) true = box29512_15_gram212_right := by decide +kernel

private def box29512_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram212_left.bind (run row29512Orientation.signs 23 0xb165b58685a454a1a165618761a5a68476816481b18661a5a1846487a1876187a685a78471842184428087408140))).map Grid.toRows)
private def box29512_15_gram213_run0 : Option (Grid 12) := box29512_15_gram213_run0Rows.map Grid.ofRows
private theorem box29512_15_gram213_run0_eq : (box29512_15_gram212_left.bind (run row29512Orientation.signs 23 0xb165b58685a454a1a165618761a5a68476816481b18661a5a1846487a1876187a685a78471842184428087408140)) = box29512_15_gram213_run0 := by decide +kernel

private theorem box29512_15_gram213_run : box29512_15_gram212_left.bind (run row29512Orientation.signs 23 0xb165b58685a454a1a165618761a5a68476816481b18661a5a1846487a1876187a685a78471842184428087408140) = box29512_15_gram213_run0 :=
  box29512_15_gram213_run0_eq

private def box29512_15_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram213_run0 0 0 0 8 (176709175010836) false).map Grid.toRows)
private def box29512_15_gram213_left : Option (Grid 12) := box29512_15_gram213_leftRows.map Grid.ofRows
private theorem box29512_15_gram213_left_eq : splitChild? row29512Orientation.signs box29512_15_gram213_run0 0 0 0 8 (176709175010836) false = box29512_15_gram213_left := by decide +kernel

private def box29512_15_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram213_run0 0 0 0 8 (176709175010836) true).map Grid.toRows)
private def box29512_15_gram213_right : Option (Grid 12) := box29512_15_gram213_rightRows.map Grid.ofRows
private theorem box29512_15_gram213_right_eq : splitChild? row29512Orientation.signs box29512_15_gram213_run0 0 0 0 8 (176709175010836) true = box29512_15_gram213_right := by decide +kernel

private def box29512_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram213_left.bind (run row29512Orientation.signs 28 0x903191b7b165b521b197b18671849781b871526187216187b186b27661a57684a18471842184918390836481b87187214280874083408140))).map Grid.toRows)
private def box29512_15_gram214_run0 : Option (Grid 12) := box29512_15_gram214_run0Rows.map Grid.ofRows
private theorem box29512_15_gram214_run0_eq : (box29512_15_gram213_left.bind (run row29512Orientation.signs 28 0x903191b7b165b521b197b18671849781b871526187216187b186b27661a57684a18471842184918390836481b87187214280874083408140)) = box29512_15_gram214_run0 := by decide +kernel

private theorem box29512_15_gram214_run : box29512_15_gram213_left.bind (run row29512Orientation.signs 28 0x903191b7b165b521b197b18671849781b871526187216187b186b27661a57684a18471842184918390836481b87187214280874083408140) = box29512_15_gram214_run0 :=
  box29512_15_gram214_run0_eq

def box29512_15_gram214 : Tree 12 := .close 28 0x903191b7b165b521b197b18671849781b871526187216187b186b27661a57684a18471842184918390836481b87187214280874083408140
private theorem box29512_15_gram214_checked : box29512_15_gram214.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram213_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram214_run (by decide +kernel)

private def box29512_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram213_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847184768164818140))).map Grid.toRows)
private def box29512_15_gram215_run0 : Option (Grid 12) := box29512_15_gram215_run0Rows.map Grid.ofRows
private theorem box29512_15_gram215_run0_eq : (box29512_15_gram213_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847184768164818140)) = box29512_15_gram215_run0 := by decide +kernel

private theorem box29512_15_gram215_run : box29512_15_gram213_right.bind (run row29512Orientation.signs 8 0x648761a5a684a1847184768164818140) = box29512_15_gram215_run0 :=
  box29512_15_gram215_run0_eq

private def box29512_15_gram215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram215_run0 0 0 4 8 (-69212540699567) false).map Grid.toRows)
private def box29512_15_gram215_left : Option (Grid 12) := box29512_15_gram215_leftRows.map Grid.ofRows
private theorem box29512_15_gram215_left_eq : splitChild? row29512Orientation.signs box29512_15_gram215_run0 0 0 4 8 (-69212540699567) false = box29512_15_gram215_left := by decide +kernel

private def box29512_15_gram215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram215_run0 0 0 4 8 (-69212540699567) true).map Grid.toRows)
private def box29512_15_gram215_right : Option (Grid 12) := box29512_15_gram215_rightRows.map Grid.ofRows
private theorem box29512_15_gram215_right_eq : splitChild? row29512Orientation.signs box29512_15_gram215_run0 0 0 4 8 (-69212540699567) true = box29512_15_gram215_right := by decide +kernel

private def box29512_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram215_left.bind (run row29512Orientation.signs 32 0x847287628671876176b996b797b661a5768496816481a65196b7648797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918397816481428083408140))).map Grid.toRows)
private def box29512_15_gram216_run0 : Option (Grid 12) := box29512_15_gram216_run0Rows.map Grid.ofRows
private theorem box29512_15_gram216_run0_eq : (box29512_15_gram215_left.bind (run row29512Orientation.signs 32 0x847287628671876176b996b797b661a5768496816481a65196b7648797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918397816481428083408140)) = box29512_15_gram216_run0 := by decide +kernel

private def box29512_15_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram216_run0.bind (run row29512Orientation.signs 6 0x847287628671876176b996b7))).map Grid.toRows)
private def box29512_15_gram216_run32 : Option (Grid 12) := box29512_15_gram216_run32Rows.map Grid.ofRows
private theorem box29512_15_gram216_run32_eq : (box29512_15_gram216_run0.bind (run row29512Orientation.signs 6 0x847287628671876176b996b7)) = box29512_15_gram216_run32 := by decide +kernel

private theorem box29512_15_gram216_run : box29512_15_gram215_left.bind (run row29512Orientation.signs 38 0x847287628671876176b996b797b661a5768496816481a65196b7648797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918397816481428083408140) = box29512_15_gram216_run32 :=
  run_from_eq row29512Orientation.signs 32 6 0x847287628671876176b996b797b661a5768496816481a65196b7648797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918397816481428083408140 box29512_15_gram216_run0_eq (box29512_15_gram216_run32_eq)

def box29512_15_gram216 : Tree 12 := .close 38 0x847287628671876176b996b797b661a5768496816481a65196b7648797b661a5a1657684978196816481a65196b76487618761a5a165a6847684a18471846184918397816481428083408140
private theorem box29512_15_gram216_checked : box29512_15_gram216.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram215_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram216_run (by decide +kernel)

private def box29512_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram215_right.bind (run row29512Orientation.signs 19 0x876176b996b797b6768497819681648196b761a5a6847684a184918397816481874083408140))).map Grid.toRows)
private def box29512_15_gram217_run0 : Option (Grid 12) := box29512_15_gram217_run0Rows.map Grid.ofRows
private theorem box29512_15_gram217_run0_eq : (box29512_15_gram215_right.bind (run row29512Orientation.signs 19 0x876176b996b797b6768497819681648196b761a5a6847684a184918397816481874083408140)) = box29512_15_gram217_run0 := by decide +kernel

private theorem box29512_15_gram217_run : box29512_15_gram215_right.bind (run row29512Orientation.signs 19 0x876176b996b797b6768497819681648196b761a5a6847684a184918397816481874083408140) = box29512_15_gram217_run0 :=
  box29512_15_gram217_run0_eq

def box29512_15_gram217 : Tree 12 := .close 19 0x876176b996b797b6768497819681648196b761a5a6847684a184918397816481874083408140
private theorem box29512_15_gram217_checked : box29512_15_gram217.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram215_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram217_run (by decide +kernel)

def box29512_15_gram215 : Tree 12 := .split 8 0x648761a5a684a1847184768164818140 4 8 (-69212540699567) box29512_15_gram216 box29512_15_gram217
private theorem box29512_15_gram215_checked : box29512_15_gram215.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram213_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram215_run box29512_15_gram215_left_eq box29512_15_gram215_right_eq box29512_15_gram216_checked box29512_15_gram217_checked

def box29512_15_gram213 : Tree 12 := .split 23 0xb165b58685a454a1a165618761a5a68476816481b18661a5a1846487a1876187a685a78471842184428087408140 0 8 (176709175010836) box29512_15_gram214 box29512_15_gram215
private theorem box29512_15_gram213_checked : box29512_15_gram213.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram212_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram213_run box29512_15_gram213_left_eq box29512_15_gram213_right_eq box29512_15_gram214_checked box29512_15_gram215_checked

private def box29512_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram212_right.bind (run row29512Orientation.signs 32 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a16585a4b8915481b87154a885a6b16585a4a68454816487618785a6b586b18685a4a68454a17681648161a5a165a184a1876187a784a68471847682978187408140))).map Grid.toRows)
private def box29512_15_gram218_run0 : Option (Grid 12) := box29512_15_gram218_run0Rows.map Grid.ofRows
private theorem box29512_15_gram218_run0_eq : (box29512_15_gram212_right.bind (run row29512Orientation.signs 32 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a16585a4b8915481b87154a885a6b16585a4a68454816487618785a6b586b18685a4a68454a17681648161a5a165a184a1876187a784a68471847682978187408140)) = box29512_15_gram218_run0 := by decide +kernel

private def box29512_15_gram218_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram218_run0.bind (run row29512Orientation.signs 21 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a165))).map Grid.toRows)
private def box29512_15_gram218_run32 : Option (Grid 12) := box29512_15_gram218_run32Rows.map Grid.ofRows
private theorem box29512_15_gram218_run32_eq : (box29512_15_gram218_run0.bind (run row29512Orientation.signs 21 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a165)) = box29512_15_gram218_run32 := by decide +kernel

private theorem box29512_15_gram218_run : box29512_15_gram212_right.bind (run row29512Orientation.signs 53 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a16585a4b8915481b87154a885a6b16585a4a68454816487618785a6b586b18685a4a68454a17681648161a5a165a184a1876187a784a68471847682978187408140) = box29512_15_gram218_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a16585a4b8915481b87154a885a6b16585a4a68454816487618785a6b586b18685a4a68454a17681648161a5a165a184a1876187a784a68471847682978187408140 box29512_15_gram218_run0_eq (box29512_15_gram218_run32_eq)

def box29512_15_gram218 : Tree 12 := .close 53 0x903191b7b16590439781b5819481b8719071b19785a497b1b89154a0b165a0415041b198b586b186a16585a4b8915481b87154a885a6b16585a4a68454816487618785a6b586b18685a4a68454a17681648161a5a165a184a1876187a784a68471847682978187408140
private theorem box29512_15_gram218_checked : box29512_15_gram218.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram212_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram218_run (by decide +kernel)

def box29512_15_gram212 : Tree 12 := .split 4 0x6482874242808130 4 8 (-63593088021572) box29512_15_gram213 box29512_15_gram218
theorem box29512_15_gram212_checked : box29512_15_gram212.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram211_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram212_run box29512_15_gram212_left_eq box29512_15_gram212_right_eq box29512_15_gram213_checked box29512_15_gram218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
