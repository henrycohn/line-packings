module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box00.Bounds

/-! # Gram checks for row 27702 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_0_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041))).map Grid.toRows)
private def box27702_0_gram70_run0 : Option (Grid 12) := box27702_0_gram70_run0Rows.map Grid.ofRows
private theorem box27702_0_gram70_run0_eq : (box27702_0_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041)) = box27702_0_gram70_run0 := by decide +kernel

private theorem box27702_0_gram70_run : box27702_0_gram0_right.bind (run row27702Orientation.signs 2 0xba81b041) = box27702_0_gram70_run0 :=
  box27702_0_gram70_run0_eq

private def box27702_0_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram70_run0 0 0 3 11 (-98870230789239) false).map Grid.toRows)
private def box27702_0_gram70_left : Option (Grid 12) := box27702_0_gram70_leftRows.map Grid.ofRows
private theorem box27702_0_gram70_left_eq : splitChild? row27702Orientation.signs box27702_0_gram70_run0 0 0 3 11 (-98870230789239) false = box27702_0_gram70_left := by decide +kernel

private def box27702_0_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram70_run0 0 0 3 11 (-98870230789239) true).map Grid.toRows)
private def box27702_0_gram70_right : Option (Grid 12) := box27702_0_gram70_rightRows.map Grid.ofRows
private theorem box27702_0_gram70_right_eq : splitChild? row27702Orientation.signs box27702_0_gram70_run0 0 0 3 11 (-98870230789239) true = box27702_0_gram70_right := by decide +kernel

private def box27702_0_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram70_left.bind (run row27702Orientation.signs 30 0x80b4b031b490b1848493908398b184b18091b031914080b4b18498b38493908398b180919140b310a9b898b3b0314031b310a1b5b193914343b1b031))).map Grid.toRows)
private def box27702_0_gram71_run0 : Option (Grid 12) := box27702_0_gram71_run0Rows.map Grid.ofRows
private theorem box27702_0_gram71_run0_eq : (box27702_0_gram70_left.bind (run row27702Orientation.signs 30 0x80b4b031b490b1848493908398b184b18091b031914080b4b18498b38493908398b180919140b310a9b898b3b0314031b310a1b5b193914343b1b031)) = box27702_0_gram71_run0 := by decide +kernel

private theorem box27702_0_gram71_run : box27702_0_gram70_left.bind (run row27702Orientation.signs 30 0x80b4b031b490b1848493908398b184b18091b031914080b4b18498b38493908398b180919140b310a9b898b3b0314031b310a1b5b193914343b1b031) = box27702_0_gram71_run0 :=
  box27702_0_gram71_run0_eq

private def box27702_0_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram71_run0 0 0 1 11 (124654312312245) false).map Grid.toRows)
private def box27702_0_gram71_left : Option (Grid 12) := box27702_0_gram71_leftRows.map Grid.ofRows
private theorem box27702_0_gram71_left_eq : splitChild? row27702Orientation.signs box27702_0_gram71_run0 0 0 1 11 (124654312312245) false = box27702_0_gram71_left := by decide +kernel

private def box27702_0_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram71_run0 0 0 1 11 (124654312312245) true).map Grid.toRows)
private def box27702_0_gram71_right : Option (Grid 12) := box27702_0_gram71_rightRows.map Grid.ofRows
private theorem box27702_0_gram71_right_eq : splitChild? row27702Orientation.signs box27702_0_gram71_run0 0 0 1 11 (124654312312245) true = box27702_0_gram71_right := by decide +kernel

private def box27702_0_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram71_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a291a981b49021909140a4b884939083b490216061b960b980b498b391b361b384939083a95398b15341b49054909140b31063b980b498b38493908360b298b184b154b150b1b031b4909140b310))).map Grid.toRows)
private def box27702_0_gram72_run0 : Option (Grid 12) := box27702_0_gram72_run0Rows.map Grid.ofRows
private theorem box27702_0_gram72_run0_eq : (box27702_0_gram71_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a291a981b49021909140a4b884939083b490216061b960b980b498b391b361b384939083a95398b15341b49054909140b31063b980b498b38493908360b298b184b154b150b1b031b4909140b310)) = box27702_0_gram72_run0 := by decide +kernel

private def box27702_0_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram72_run0.bind (run row27702Orientation.signs 10 0xb062b24042a7a291a981b49021909140a4b88493))).map Grid.toRows)
private def box27702_0_gram72_run32 : Option (Grid 12) := box27702_0_gram72_run32Rows.map Grid.ofRows
private theorem box27702_0_gram72_run32_eq : (box27702_0_gram72_run0.bind (run row27702Orientation.signs 10 0xb062b24042a7a291a981b49021909140a4b88493)) = box27702_0_gram72_run32 := by decide +kernel

private theorem box27702_0_gram72_run : box27702_0_gram71_left.bind (run row27702Orientation.signs 42 0xb062b24042a7a291a981b49021909140a4b884939083b490216061b960b980b498b391b361b384939083a95398b15341b49054909140b31063b980b498b38493908360b298b184b154b150b1b031b4909140b310) = box27702_0_gram72_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xb062b24042a7a291a981b49021909140a4b884939083b490216061b960b980b498b391b361b384939083a95398b15341b49054909140b31063b980b498b38493908360b298b184b154b150b1b031b4909140b310 box27702_0_gram72_run0_eq (box27702_0_gram72_run32_eq)

def box27702_0_gram72 : Tree 12 := .close 42 0xb062b24042a7a291a981b49021909140a4b884939083b490216061b960b980b498b391b361b384939083a95398b15341b49054909140b31063b980b498b38493908360b298b184b154b150b1b031b4909140b310
private theorem box27702_0_gram72_checked : box27702_0_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram71_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram72_run (by decide +kernel)

private def box27702_0_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram71_right.bind (run row27702Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27702_0_gram73_run0 : Option (Grid 12) := box27702_0_gram73_run0Rows.map Grid.ofRows
private theorem box27702_0_gram73_run0_eq : (box27702_0_gram71_right.bind (run row27702Orientation.signs 1 0xb031)) = box27702_0_gram73_run0 := by decide +kernel

private theorem box27702_0_gram73_run : box27702_0_gram71_right.bind (run row27702Orientation.signs 1 0xb031) = box27702_0_gram73_run0 :=
  box27702_0_gram73_run0_eq

def box27702_0_gram73 : Tree 12 := .close 1 0xb031
private theorem box27702_0_gram73_checked : box27702_0_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram71_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram73_run (by decide +kernel)

def box27702_0_gram71 : Tree 12 := .split 30 0x80b4b031b490b1848493908398b184b18091b031914080b4b18498b38493908398b180919140b310a9b898b3b0314031b310a1b5b193914343b1b031 1 11 (124654312312245) box27702_0_gram72 box27702_0_gram73
private theorem box27702_0_gram71_checked : box27702_0_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram71_run box27702_0_gram71_left_eq box27702_0_gram71_right_eq box27702_0_gram72_checked box27702_0_gram73_checked

private def box27702_0_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram70_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_0_gram74_run0 : Option (Grid 12) := box27702_0_gram74_run0Rows.map Grid.ofRows
private theorem box27702_0_gram74_run0_eq : (box27702_0_gram70_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_0_gram74_run0 := by decide +kernel

private theorem box27702_0_gram74_run : box27702_0_gram70_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_0_gram74_run0 :=
  box27702_0_gram74_run0_eq

private def box27702_0_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram74_run0 0 0 1 11 (150179023236521) false).map Grid.toRows)
private def box27702_0_gram74_left : Option (Grid 12) := box27702_0_gram74_leftRows.map Grid.ofRows
private theorem box27702_0_gram74_left_eq : splitChild? row27702Orientation.signs box27702_0_gram74_run0 0 0 1 11 (150179023236521) false = box27702_0_gram74_left := by decide +kernel

private def box27702_0_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram74_run0 0 0 1 11 (150179023236521) true).map Grid.toRows)
private def box27702_0_gram74_right : Option (Grid 12) := box27702_0_gram74_rightRows.map Grid.ofRows
private theorem box27702_0_gram74_right_eq : splitChild? row27702Orientation.signs box27702_0_gram74_run0 0 0 1 11 (150179023236521) true = box27702_0_gram74_right := by decide +kernel

private def box27702_0_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram74_left.bind (run row27702Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27702_0_gram75_run0 : Option (Grid 12) := box27702_0_gram75_run0Rows.map Grid.ofRows
private theorem box27702_0_gram75_run0_eq : (box27702_0_gram74_left.bind (run row27702Orientation.signs 1 0xa1b5)) = box27702_0_gram75_run0 := by decide +kernel

private theorem box27702_0_gram75_run : box27702_0_gram74_left.bind (run row27702Orientation.signs 1 0xa1b5) = box27702_0_gram75_run0 :=
  box27702_0_gram75_run0_eq

private def box27702_0_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram75_run0 0 0 3 11 (-70217550724844) false).map Grid.toRows)
private def box27702_0_gram75_left : Option (Grid 12) := box27702_0_gram75_leftRows.map Grid.ofRows
private theorem box27702_0_gram75_left_eq : splitChild? row27702Orientation.signs box27702_0_gram75_run0 0 0 3 11 (-70217550724844) false = box27702_0_gram75_left := by decide +kernel

private def box27702_0_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram75_run0 0 0 3 11 (-70217550724844) true).map Grid.toRows)
private def box27702_0_gram75_right : Option (Grid 12) := box27702_0_gram75_rightRows.map Grid.ofRows
private theorem box27702_0_gram75_right_eq : splitChild? row27702Orientation.signs box27702_0_gram75_run0 0 0 3 11 (-70217550724844) true = box27702_0_gram75_right := by decide +kernel

private def box27702_0_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram75_left.bind (run row27702Orientation.signs 2 0x63b998b3))).map Grid.toRows)
private def box27702_0_gram76_run0 : Option (Grid 12) := box27702_0_gram76_run0Rows.map Grid.ofRows
private theorem box27702_0_gram76_run0_eq : (box27702_0_gram75_left.bind (run row27702Orientation.signs 2 0x63b998b3)) = box27702_0_gram76_run0 := by decide +kernel

private theorem box27702_0_gram76_run : box27702_0_gram75_left.bind (run row27702Orientation.signs 2 0x63b998b3) = box27702_0_gram76_run0 :=
  box27702_0_gram76_run0_eq

private def box27702_0_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram76_run0 0 0 1 11 (127417499042752) false).map Grid.toRows)
private def box27702_0_gram76_left : Option (Grid 12) := box27702_0_gram76_leftRows.map Grid.ofRows
private theorem box27702_0_gram76_left_eq : splitChild? row27702Orientation.signs box27702_0_gram76_run0 0 0 1 11 (127417499042752) false = box27702_0_gram76_left := by decide +kernel

private def box27702_0_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram76_run0 0 0 1 11 (127417499042752) true).map Grid.toRows)
private def box27702_0_gram76_right : Option (Grid 12) := box27702_0_gram76_rightRows.map Grid.ofRows
private theorem box27702_0_gram76_right_eq : splitChild? row27702Orientation.signs box27702_0_gram76_run0 0 0 1 11 (127417499042752) true = box27702_0_gram76_right := by decide +kernel

private def box27702_0_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram76_left.bind (run row27702Orientation.signs 3 0x84b143b1b031))).map Grid.toRows)
private def box27702_0_gram77_run0 : Option (Grid 12) := box27702_0_gram77_run0Rows.map Grid.ofRows
private theorem box27702_0_gram77_run0_eq : (box27702_0_gram76_left.bind (run row27702Orientation.signs 3 0x84b143b1b031)) = box27702_0_gram77_run0 := by decide +kernel

private theorem box27702_0_gram77_run : box27702_0_gram76_left.bind (run row27702Orientation.signs 3 0x84b143b1b031) = box27702_0_gram77_run0 :=
  box27702_0_gram77_run0_eq

private def box27702_0_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram77_run0 0 0 3 11 (-84543890757042) false).map Grid.toRows)
private def box27702_0_gram77_left : Option (Grid 12) := box27702_0_gram77_leftRows.map Grid.ofRows
private theorem box27702_0_gram77_left_eq : splitChild? row27702Orientation.signs box27702_0_gram77_run0 0 0 3 11 (-84543890757042) false = box27702_0_gram77_left := by decide +kernel

private def box27702_0_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram77_run0 0 0 3 11 (-84543890757042) true).map Grid.toRows)
private def box27702_0_gram77_right : Option (Grid 12) := box27702_0_gram77_rightRows.map Grid.ofRows
private theorem box27702_0_gram77_right_eq : splitChild? row27702Orientation.signs box27702_0_gram77_run0 0 0 3 11 (-84543890757042) true = box27702_0_gram77_right := by decide +kernel

private def box27702_0_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram77_left.bind (run row27702Orientation.signs 23 0x10b3b04242b0b240b42042a7a291a981a4812190a4b892b684939083b263809163b9a9b898b391b380b343b1b031))).map Grid.toRows)
private def box27702_0_gram78_run0 : Option (Grid 12) := box27702_0_gram78_run0Rows.map Grid.ofRows
private theorem box27702_0_gram78_run0_eq : (box27702_0_gram77_left.bind (run row27702Orientation.signs 23 0x10b3b04242b0b240b42042a7a291a981a4812190a4b892b684939083b263809163b9a9b898b391b380b343b1b031)) = box27702_0_gram78_run0 := by decide +kernel

private theorem box27702_0_gram78_run : box27702_0_gram77_left.bind (run row27702Orientation.signs 23 0x10b3b04242b0b240b42042a7a291a981a4812190a4b892b684939083b263809163b9a9b898b391b380b343b1b031) = box27702_0_gram78_run0 :=
  box27702_0_gram78_run0_eq

def box27702_0_gram78 : Tree 12 := .close 23 0x10b3b04242b0b240b42042a7a291a981a4812190a4b892b684939083b263809163b9a9b898b391b380b343b1b031
private theorem box27702_0_gram78_checked : box27702_0_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram77_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram78_run (by decide +kernel)

private def box27702_0_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram77_right.bind (run row27702Orientation.signs 22 0x92b6b2633210219092b6b2633210ba8585632190a4b892b652b686b365b38493b26321b063b998b391b3b263))).map Grid.toRows)
private def box27702_0_gram79_run0 : Option (Grid 12) := box27702_0_gram79_run0Rows.map Grid.ofRows
private theorem box27702_0_gram79_run0_eq : (box27702_0_gram77_right.bind (run row27702Orientation.signs 22 0x92b6b2633210219092b6b2633210ba8585632190a4b892b652b686b365b38493b26321b063b998b391b3b263)) = box27702_0_gram79_run0 := by decide +kernel

private theorem box27702_0_gram79_run : box27702_0_gram77_right.bind (run row27702Orientation.signs 22 0x92b6b2633210219092b6b2633210ba8585632190a4b892b652b686b365b38493b26321b063b998b391b3b263) = box27702_0_gram79_run0 :=
  box27702_0_gram79_run0_eq

private def box27702_0_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram79_run0 0 0 1 11 (116036736945868) false).map Grid.toRows)
private def box27702_0_gram79_left : Option (Grid 12) := box27702_0_gram79_leftRows.map Grid.ofRows
private theorem box27702_0_gram79_left_eq : splitChild? row27702Orientation.signs box27702_0_gram79_run0 0 0 1 11 (116036736945868) false = box27702_0_gram79_left := by decide +kernel

private def box27702_0_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram79_run0 0 0 1 11 (116036736945868) true).map Grid.toRows)
private def box27702_0_gram79_right : Option (Grid 12) := box27702_0_gram79_rightRows.map Grid.ofRows
private theorem box27702_0_gram79_right_eq : splitChild? row27702Orientation.signs box27702_0_gram79_run0 0 0 1 11 (116036736945868) true = box27702_0_gram79_right := by decide +kernel

private def box27702_0_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram79_left.bind (run row27702Orientation.signs 10 0xb42042a7a472a2b1ba81a48142b021b081b3b031))).map Grid.toRows)
private def box27702_0_gram80_run0 : Option (Grid 12) := box27702_0_gram80_run0Rows.map Grid.ofRows
private theorem box27702_0_gram80_run0_eq : (box27702_0_gram79_left.bind (run row27702Orientation.signs 10 0xb42042a7a472a2b1ba81a48142b021b081b3b031)) = box27702_0_gram80_run0 := by decide +kernel

private theorem box27702_0_gram80_run : box27702_0_gram79_left.bind (run row27702Orientation.signs 10 0xb42042a7a472a2b1ba81a48142b021b081b3b031) = box27702_0_gram80_run0 :=
  box27702_0_gram80_run0_eq

def box27702_0_gram80 : Tree 12 := .close 10 0xb42042a7a472a2b1ba81a48142b021b081b3b031
private theorem box27702_0_gram80_checked : box27702_0_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram79_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram80_run (by decide +kernel)

private def box27702_0_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram79_right.bind (run row27702Orientation.signs 32 0x321032ba21baa3b8b296a1b592a5a274ba53a47252b1a291a981a4815341ba21a92142b021b05490a9b8a3b842a7a1b591b3849354b143b1a2b150b1ba81b041b0312190))).map Grid.toRows)
private def box27702_0_gram81_run0 : Option (Grid 12) := box27702_0_gram81_run0Rows.map Grid.ofRows
private theorem box27702_0_gram81_run0_eq : (box27702_0_gram79_right.bind (run row27702Orientation.signs 32 0x321032ba21baa3b8b296a1b592a5a274ba53a47252b1a291a981a4815341ba21a92142b021b05490a9b8a3b842a7a1b591b3849354b143b1a2b150b1ba81b041b0312190)) = box27702_0_gram81_run0 := by decide +kernel

private def box27702_0_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram81_run0.bind (run row27702Orientation.signs 2 0x321032ba))).map Grid.toRows)
private def box27702_0_gram81_run32 : Option (Grid 12) := box27702_0_gram81_run32Rows.map Grid.ofRows
private theorem box27702_0_gram81_run32_eq : (box27702_0_gram81_run0.bind (run row27702Orientation.signs 2 0x321032ba)) = box27702_0_gram81_run32 := by decide +kernel

private theorem box27702_0_gram81_run : box27702_0_gram79_right.bind (run row27702Orientation.signs 34 0x321032ba21baa3b8b296a1b592a5a274ba53a47252b1a291a981a4815341ba21a92142b021b05490a9b8a3b842a7a1b591b3849354b143b1a2b150b1ba81b041b0312190) = box27702_0_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x321032ba21baa3b8b296a1b592a5a274ba53a47252b1a291a981a4815341ba21a92142b021b05490a9b8a3b842a7a1b591b3849354b143b1a2b150b1ba81b041b0312190 box27702_0_gram81_run0_eq (box27702_0_gram81_run32_eq)

def box27702_0_gram81 : Tree 12 := .close 34 0x321032ba21baa3b8b296a1b592a5a274ba53a47252b1a291a981a4815341ba21a92142b021b05490a9b8a3b842a7a1b591b3849354b143b1a2b150b1ba81b041b0312190
private theorem box27702_0_gram81_checked : box27702_0_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram81_run (by decide +kernel)

def box27702_0_gram79 : Tree 12 := .split 22 0x92b6b2633210219092b6b2633210ba8585632190a4b892b652b686b365b38493b26321b063b998b391b3b263 1 11 (116036736945868) box27702_0_gram80 box27702_0_gram81
private theorem box27702_0_gram79_checked : box27702_0_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram77_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram79_run box27702_0_gram79_left_eq box27702_0_gram79_right_eq box27702_0_gram80_checked box27702_0_gram81_checked

def box27702_0_gram77 : Tree 12 := .split 3 0x84b143b1b031 3 11 (-84543890757042) box27702_0_gram78 box27702_0_gram79
private theorem box27702_0_gram77_checked : box27702_0_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram76_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram77_run box27702_0_gram77_left_eq box27702_0_gram77_right_eq box27702_0_gram78_checked box27702_0_gram79_checked

private def box27702_0_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram76_right.bind (run row27702Orientation.signs 21 0xb240b42042a7b493a291a981a481403142b021b0b310a9b8a1b581b4b4938493914343b1ba81b041b031))).map Grid.toRows)
private def box27702_0_gram82_run0 : Option (Grid 12) := box27702_0_gram82_run0Rows.map Grid.ofRows
private theorem box27702_0_gram82_run0_eq : (box27702_0_gram76_right.bind (run row27702Orientation.signs 21 0xb240b42042a7b493a291a981a481403142b021b0b310a9b8a1b581b4b4938493914343b1ba81b041b031)) = box27702_0_gram82_run0 := by decide +kernel

private theorem box27702_0_gram82_run : box27702_0_gram76_right.bind (run row27702Orientation.signs 21 0xb240b42042a7b493a291a981a481403142b021b0b310a9b8a1b581b4b4938493914343b1ba81b041b031) = box27702_0_gram82_run0 :=
  box27702_0_gram82_run0_eq

def box27702_0_gram82 : Tree 12 := .close 21 0xb240b42042a7b493a291a981a481403142b021b0b310a9b8a1b581b4b4938493914343b1ba81b041b031
private theorem box27702_0_gram82_checked : box27702_0_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram82_run (by decide +kernel)

def box27702_0_gram76 : Tree 12 := .split 2 0x63b998b3 1 11 (127417499042752) box27702_0_gram77 box27702_0_gram82
private theorem box27702_0_gram76_checked : box27702_0_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram75_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram76_run box27702_0_gram76_left_eq box27702_0_gram76_right_eq box27702_0_gram77_checked box27702_0_gram82_checked

private def box27702_0_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram75_right.bind (run row27702Orientation.signs 12 0x92b682b6b3868563b26386b998b365b3b38686b963b898b3))).map Grid.toRows)
private def box27702_0_gram83_run0 : Option (Grid 12) := box27702_0_gram83_run0Rows.map Grid.ofRows
private theorem box27702_0_gram83_run0_eq : (box27702_0_gram75_right.bind (run row27702Orientation.signs 12 0x92b682b6b3868563b26386b998b365b3b38686b963b898b3)) = box27702_0_gram83_run0 := by decide +kernel

private theorem box27702_0_gram83_run : box27702_0_gram75_right.bind (run row27702Orientation.signs 12 0x92b682b6b3868563b26386b998b365b3b38686b963b898b3) = box27702_0_gram83_run0 :=
  box27702_0_gram83_run0_eq

private def box27702_0_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram83_run0 0 0 1 11 (127417499042752) false).map Grid.toRows)
private def box27702_0_gram83_left : Option (Grid 12) := box27702_0_gram83_leftRows.map Grid.ofRows
private theorem box27702_0_gram83_left_eq : splitChild? row27702Orientation.signs box27702_0_gram83_run0 0 0 1 11 (127417499042752) false = box27702_0_gram83_left := by decide +kernel

private def box27702_0_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram83_run0 0 0 1 11 (127417499042752) true).map Grid.toRows)
private def box27702_0_gram83_right : Option (Grid 12) := box27702_0_gram83_rightRows.map Grid.ofRows
private theorem box27702_0_gram83_right_eq : splitChild? row27702Orientation.signs box27702_0_gram83_run0 0 0 1 11 (127417499042752) true = box27702_0_gram83_right := by decide +kernel

private def box27702_0_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram83_left.bind (run row27702Orientation.signs 5 0x21b0b263321021b0b031))).map Grid.toRows)
private def box27702_0_gram84_run0 : Option (Grid 12) := box27702_0_gram84_run0Rows.map Grid.ofRows
private theorem box27702_0_gram84_run0_eq : (box27702_0_gram83_left.bind (run row27702Orientation.signs 5 0x21b0b263321021b0b031)) = box27702_0_gram84_run0 := by decide +kernel

private theorem box27702_0_gram84_run : box27702_0_gram83_left.bind (run row27702Orientation.signs 5 0x21b0b263321021b0b031) = box27702_0_gram84_run0 :=
  box27702_0_gram84_run0_eq

private def box27702_0_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram84_run0 0 0 3 11 (-58669227240759) false).map Grid.toRows)
private def box27702_0_gram84_left : Option (Grid 12) := box27702_0_gram84_leftRows.map Grid.ofRows
private theorem box27702_0_gram84_left_eq : splitChild? row27702Orientation.signs box27702_0_gram84_run0 0 0 3 11 (-58669227240759) false = box27702_0_gram84_left := by decide +kernel

private def box27702_0_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_0_gram84_run0 0 0 3 11 (-58669227240759) true).map Grid.toRows)
private def box27702_0_gram84_right : Option (Grid 12) := box27702_0_gram84_rightRows.map Grid.ofRows
private theorem box27702_0_gram84_right_eq : splitChild? row27702Orientation.signs box27702_0_gram84_run0 0 0 3 11 (-58669227240759) true = box27702_0_gram84_right := by decide +kernel

private def box27702_0_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram84_left.bind (run row27702Orientation.signs 25 0x312021a8a1b5a28182613261ba212130321061b8b2638163326121b0321086b361b3b263a2b121b063b961b5b263b0313210))).map Grid.toRows)
private def box27702_0_gram85_run0 : Option (Grid 12) := box27702_0_gram85_run0Rows.map Grid.ofRows
private theorem box27702_0_gram85_run0_eq : (box27702_0_gram84_left.bind (run row27702Orientation.signs 25 0x312021a8a1b5a28182613261ba212130321061b8b2638163326121b0321086b361b3b263a2b121b063b961b5b263b0313210)) = box27702_0_gram85_run0 := by decide +kernel

private theorem box27702_0_gram85_run : box27702_0_gram84_left.bind (run row27702Orientation.signs 25 0x312021a8a1b5a28182613261ba212130321061b8b2638163326121b0321086b361b3b263a2b121b063b961b5b263b0313210) = box27702_0_gram85_run0 :=
  box27702_0_gram85_run0_eq

def box27702_0_gram85 : Tree 12 := .close 25 0x312021a8a1b5a28182613261ba212130321061b8b2638163326121b0321086b361b3b263a2b121b063b961b5b263b0313210
private theorem box27702_0_gram85_checked : box27702_0_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram84_left = true :=
  Tree.checkToFrom_close_eq box27702_0_gram85_run (by decide +kernel)

private def box27702_0_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram84_right.bind (run row27702Orientation.signs 2 0xb39898b3))).map Grid.toRows)
private def box27702_0_gram86_run0 : Option (Grid 12) := box27702_0_gram86_run0Rows.map Grid.ofRows
private theorem box27702_0_gram86_run0_eq : (box27702_0_gram84_right.bind (run row27702Orientation.signs 2 0xb39898b3)) = box27702_0_gram86_run0 := by decide +kernel

private theorem box27702_0_gram86_run : box27702_0_gram84_right.bind (run row27702Orientation.signs 2 0xb39898b3) = box27702_0_gram86_run0 :=
  box27702_0_gram86_run0_eq

def box27702_0_gram86 : Tree 12 := .close 2 0xb39898b3
private theorem box27702_0_gram86_checked : box27702_0_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram84_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram86_run (by decide +kernel)

def box27702_0_gram84 : Tree 12 := .split 5 0x21b0b263321021b0b031 3 11 (-58669227240759) box27702_0_gram85 box27702_0_gram86
private theorem box27702_0_gram84_checked : box27702_0_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram83_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram84_run box27702_0_gram84_left_eq box27702_0_gram84_right_eq box27702_0_gram85_checked box27702_0_gram86_checked

private def box27702_0_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram83_right.bind (run row27702Orientation.signs 32 0x924142314290924091402130321042a792b632b4a481a28121b0b240824042a781b590838563a2918091a981a48182615341403142b021b05490a9b861b8a1b581b5618464b391b380b3849384b154b143b150b1ba81b041b031))).map Grid.toRows)
private def box27702_0_gram87_run0 : Option (Grid 12) := box27702_0_gram87_run0Rows.map Grid.ofRows
private theorem box27702_0_gram87_run0_eq : (box27702_0_gram83_right.bind (run row27702Orientation.signs 32 0x924142314290924091402130321042a792b632b4a481a28121b0b240824042a781b590838563a2918091a981a48182615341403142b021b05490a9b861b8a1b581b5618464b391b380b3849384b154b143b150b1ba81b041b031)) = box27702_0_gram87_run0 := by decide +kernel

private def box27702_0_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram87_run0.bind (run row27702Orientation.signs 13 0x924142314290924091402130321042a792b632b4a481a28121b0))).map Grid.toRows)
private def box27702_0_gram87_run32 : Option (Grid 12) := box27702_0_gram87_run32Rows.map Grid.ofRows
private theorem box27702_0_gram87_run32_eq : (box27702_0_gram87_run0.bind (run row27702Orientation.signs 13 0x924142314290924091402130321042a792b632b4a481a28121b0)) = box27702_0_gram87_run32 := by decide +kernel

private theorem box27702_0_gram87_run : box27702_0_gram83_right.bind (run row27702Orientation.signs 45 0x924142314290924091402130321042a792b632b4a481a28121b0b240824042a781b590838563a2918091a981a48182615341403142b021b05490a9b861b8a1b581b5618464b391b380b3849384b154b143b150b1ba81b041b031) = box27702_0_gram87_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0x924142314290924091402130321042a792b632b4a481a28121b0b240824042a781b590838563a2918091a981a48182615341403142b021b05490a9b861b8a1b581b5618464b391b380b3849384b154b143b150b1ba81b041b031 box27702_0_gram87_run0_eq (box27702_0_gram87_run32_eq)

def box27702_0_gram87 : Tree 12 := .close 45 0x924142314290924091402130321042a792b632b4a481a28121b0b240824042a781b590838563a2918091a981a48182615341403142b021b05490a9b861b8a1b581b5618464b391b380b3849384b154b143b150b1ba81b041b031
private theorem box27702_0_gram87_checked : box27702_0_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram83_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram87_run (by decide +kernel)

def box27702_0_gram83 : Tree 12 := .split 12 0x92b682b6b3868563b26386b998b365b3b38686b963b898b3 1 11 (127417499042752) box27702_0_gram84 box27702_0_gram87
private theorem box27702_0_gram83_checked : box27702_0_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram75_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram83_run box27702_0_gram83_left_eq box27702_0_gram83_right_eq box27702_0_gram84_checked box27702_0_gram87_checked

def box27702_0_gram75 : Tree 12 := .split 1 0xa1b5 3 11 (-70217550724844) box27702_0_gram76 box27702_0_gram83
private theorem box27702_0_gram75_checked : box27702_0_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram74_left = true :=
  Tree.checkToFrom_split_eq box27702_0_gram75_run box27702_0_gram75_left_eq box27702_0_gram75_right_eq box27702_0_gram76_checked box27702_0_gram83_checked

private def box27702_0_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_0_gram74_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1))).map Grid.toRows)
private def box27702_0_gram88_run0 : Option (Grid 12) := box27702_0_gram88_run0Rows.map Grid.ofRows
private theorem box27702_0_gram88_run0_eq : (box27702_0_gram74_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1)) = box27702_0_gram88_run0 := by decide +kernel

private theorem box27702_0_gram88_run : box27702_0_gram74_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1) = box27702_0_gram88_run0 :=
  box27702_0_gram88_run0_eq

def box27702_0_gram88 : Tree 12 := .close 4 0x984398b184b143b1
private theorem box27702_0_gram88_checked : box27702_0_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram74_right = true :=
  Tree.checkToFrom_close_eq box27702_0_gram88_run (by decide +kernel)

def box27702_0_gram74 : Tree 12 := .split 1 0xb386 1 11 (150179023236521) box27702_0_gram75 box27702_0_gram88
private theorem box27702_0_gram74_checked : box27702_0_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram70_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram74_run box27702_0_gram74_left_eq box27702_0_gram74_right_eq box27702_0_gram75_checked box27702_0_gram88_checked

def box27702_0_gram70 : Tree 12 := .split 2 0xba81b041 3 11 (-98870230789239) box27702_0_gram71 box27702_0_gram74
theorem box27702_0_gram70_checked : box27702_0_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_0_gram70_run box27702_0_gram70_left_eq box27702_0_gram70_right_eq box27702_0_gram71_checked box27702_0_gram74_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
