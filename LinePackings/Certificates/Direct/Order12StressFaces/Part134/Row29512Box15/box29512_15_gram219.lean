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
private def box29512_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram211_right.bind (run row29512Orientation.signs 1 0x8320))).map Grid.toRows)
private def box29512_15_gram219_run0 : Option (Grid 12) := box29512_15_gram219_run0Rows.map Grid.ofRows
private theorem box29512_15_gram219_run0_eq : (box29512_15_gram211_right.bind (run row29512Orientation.signs 1 0x8320)) = box29512_15_gram219_run0 := by decide +kernel

private theorem box29512_15_gram219_run : box29512_15_gram211_right.bind (run row29512Orientation.signs 1 0x8320) = box29512_15_gram219_run0 :=
  box29512_15_gram219_run0_eq

private def box29512_15_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram219_run0 0 0 4 8 (-63593088021572) false).map Grid.toRows)
private def box29512_15_gram219_left : Option (Grid 12) := box29512_15_gram219_leftRows.map Grid.ofRows
private theorem box29512_15_gram219_left_eq : splitChild? row29512Orientation.signs box29512_15_gram219_run0 0 0 4 8 (-63593088021572) false = box29512_15_gram219_left := by decide +kernel

private def box29512_15_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram219_run0 0 0 4 8 (-63593088021572) true).map Grid.toRows)
private def box29512_15_gram219_right : Option (Grid 12) := box29512_15_gram219_rightRows.map Grid.ofRows
private theorem box29512_15_gram219_right_eq : splitChild? row29512Orientation.signs box29512_15_gram219_run0 0 0 4 8 (-63593088021572) true = box29512_15_gram219_right := by decide +kernel

private theorem box29512_15_gram220_run : box29512_15_gram219_left.bind (run row29512Orientation.signs 0 0x0) = box29512_15_gram219_left :=
  run_from_zero row29512Orientation.signs 0 box29512_15_gram219_left

private def box29512_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram219_left 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram220_left : Option (Grid 12) := box29512_15_gram220_leftRows.map Grid.ofRows
private theorem box29512_15_gram220_left_eq : splitChild? row29512Orientation.signs box29512_15_gram219_left 0 0 0 8 (198702296769904) false = box29512_15_gram220_left := by decide +kernel

private def box29512_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram219_left 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram220_right : Option (Grid 12) := box29512_15_gram220_rightRows.map Grid.ofRows
private theorem box29512_15_gram220_right_eq : splitChild? row29512Orientation.signs box29512_15_gram219_left 0 0 0 8 (198702296769904) true = box29512_15_gram220_right := by decide +kernel

private def box29512_15_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram220_left.bind (run row29512Orientation.signs 17 0x61a5a18461846487a187a685a7847184a08276818740a28487314280834081408130))).map Grid.toRows)
private def box29512_15_gram221_run0 : Option (Grid 12) := box29512_15_gram221_run0Rows.map Grid.ofRows
private theorem box29512_15_gram221_run0_eq : (box29512_15_gram220_left.bind (run row29512Orientation.signs 17 0x61a5a18461846487a187a685a7847184a08276818740a28487314280834081408130)) = box29512_15_gram221_run0 := by decide +kernel

private theorem box29512_15_gram221_run : box29512_15_gram220_left.bind (run row29512Orientation.signs 17 0x61a5a18461846487a187a685a7847184a08276818740a28487314280834081408130) = box29512_15_gram221_run0 :=
  box29512_15_gram221_run0_eq

private def box29512_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram221_run0 0 0 4 8 (-69212540699567) false).map Grid.toRows)
private def box29512_15_gram221_left : Option (Grid 12) := box29512_15_gram221_leftRows.map Grid.ofRows
private theorem box29512_15_gram221_left_eq : splitChild? row29512Orientation.signs box29512_15_gram221_run0 0 0 4 8 (-69212540699567) false = box29512_15_gram221_left := by decide +kernel

private def box29512_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram221_run0 0 0 4 8 (-69212540699567) true).map Grid.toRows)
private def box29512_15_gram221_right : Option (Grid 12) := box29512_15_gram221_rightRows.map Grid.ofRows
private theorem box29512_15_gram221_right_eq : splitChild? row29512Orientation.signs box29512_15_gram221_run0 0 0 4 8 (-69212540699567) true = box29512_15_gram221_right := by decide +kernel

private def box29512_15_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram221_left.bind (run row29512Orientation.signs 15 0x96b7b58661a585a4a6847684618454a19781648161a5a184918383408140))).map Grid.toRows)
private def box29512_15_gram222_run0 : Option (Grid 12) := box29512_15_gram222_run0Rows.map Grid.ofRows
private theorem box29512_15_gram222_run0_eq : (box29512_15_gram221_left.bind (run row29512Orientation.signs 15 0x96b7b58661a585a4a6847684618454a19781648161a5a184918383408140)) = box29512_15_gram222_run0 := by decide +kernel

private theorem box29512_15_gram222_run : box29512_15_gram221_left.bind (run row29512Orientation.signs 15 0x96b7b58661a585a4a6847684618454a19781648161a5a184918383408140) = box29512_15_gram222_run0 :=
  box29512_15_gram222_run0_eq

private def box29512_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram222_run0 0 0 0 8 (193204016330137) false).map Grid.toRows)
private def box29512_15_gram222_left : Option (Grid 12) := box29512_15_gram222_leftRows.map Grid.ofRows
private theorem box29512_15_gram222_left_eq : splitChild? row29512Orientation.signs box29512_15_gram222_run0 0 0 0 8 (193204016330137) false = box29512_15_gram222_left := by decide +kernel

private def box29512_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram222_run0 0 0 0 8 (193204016330137) true).map Grid.toRows)
private def box29512_15_gram222_right : Option (Grid 12) := box29512_15_gram222_rightRows.map Grid.ofRows
private theorem box29512_15_gram222_right_eq : splitChild? row29512Orientation.signs box29512_15_gram222_run0 0 0 0 8 (193204016330137) true = box29512_15_gram222_right := by decide +kernel

private def box29512_15_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram222_left.bind (run row29512Orientation.signs 32 0x61b996b791b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a6847684a1847184618491836472874286429781968164814280874083408140))).map Grid.toRows)
private def box29512_15_gram223_run0 : Option (Grid 12) := box29512_15_gram223_run0Rows.map Grid.ofRows
private theorem box29512_15_gram223_run0_eq : (box29512_15_gram222_left.bind (run row29512Orientation.signs 32 0x61b996b791b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a6847684a1847184618491836472874286429781968164814280874083408140)) = box29512_15_gram223_run0 := by decide +kernel

private def box29512_15_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram223_run0.bind (run row29512Orientation.signs 3 0x61b996b791b7))).map Grid.toRows)
private def box29512_15_gram223_run32 : Option (Grid 12) := box29512_15_gram223_run32Rows.map Grid.ofRows
private theorem box29512_15_gram223_run32_eq : (box29512_15_gram223_run0.bind (run row29512Orientation.signs 3 0x61b996b791b7)) = box29512_15_gram223_run32 := by decide +kernel

private theorem box29512_15_gram223_run : box29512_15_gram222_left.bind (run row29512Orientation.signs 35 0x61b996b791b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a6847684a1847184618491836472874286429781968164814280874083408140) = box29512_15_gram223_run32 :=
  run_from_eq row29512Orientation.signs 32 3 0x61b996b791b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a6847684a1847184618491836472874286429781968164814280874083408140 box29512_15_gram223_run0_eq (box29512_15_gram223_run32_eq)

def box29512_15_gram223 : Tree 12 := .close 35 0x61b996b791b7b19797b6b18661a576848642b891978196816481a65196b797b6b18661a5b165a6847684a1847184618491836472874286429781968164814280874083408140
private theorem box29512_15_gram223_checked : box29512_15_gram223.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram222_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram223_run (by decide +kernel)

private def box29512_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram222_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968164817184918364728742428083408140))).map Grid.toRows)
private def box29512_15_gram224_run0 : Option (Grid 12) := box29512_15_gram224_run0Rows.map Grid.ofRows
private theorem box29512_15_gram224_run0_eq : (box29512_15_gram222_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968164817184918364728742428083408140)) = box29512_15_gram224_run0 := by decide +kernel

private theorem box29512_15_gram224_run : box29512_15_gram222_right.bind (run row29512Orientation.signs 14 0x76b996b797b676849781968164817184918364728742428083408140) = box29512_15_gram224_run0 :=
  box29512_15_gram224_run0_eq

def box29512_15_gram224 : Tree 12 := .close 14 0x76b996b797b676849781968164817184918364728742428083408140
private theorem box29512_15_gram224_checked : box29512_15_gram224.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram222_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram224_run (by decide +kernel)

def box29512_15_gram222 : Tree 12 := .split 15 0x96b7b58661a585a4a6847684618454a19781648161a5a184918383408140 0 8 (193204016330137) box29512_15_gram223 box29512_15_gram224
private theorem box29512_15_gram222_checked : box29512_15_gram222.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram221_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram222_run box29512_15_gram222_left_eq box29512_15_gram222_right_eq box29512_15_gram223_checked box29512_15_gram224_checked

private def box29512_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram221_right.bind (run row29512Orientation.signs 32 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b797b6b58685a4a68476846184b86454a1978196816481a34096b7648761a5a6847684a284a184718461842184a084918397819481648142803280874083408140))).map Grid.toRows)
private def box29512_15_gram225_run0 : Option (Grid 12) := box29512_15_gram225_run0Rows.map Grid.ofRows
private theorem box29512_15_gram225_run0_eq : (box29512_15_gram221_right.bind (run row29512Orientation.signs 32 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b797b6b58685a4a68476846184b86454a1978196816481a34096b7648761a5a6847684a284a184718461842184a084918397819481648142803280874083408140)) = box29512_15_gram225_run0 := by decide +kernel

private def box29512_15_gram225_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram225_run0.bind (run row29512Orientation.signs 32 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b7))).map Grid.toRows)
private def box29512_15_gram225_run32 : Option (Grid 12) := box29512_15_gram225_run32Rows.map Grid.ofRows
private theorem box29512_15_gram225_run32_eq : (box29512_15_gram225_run0.bind (run row29512Orientation.signs 32 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b7)) = box29512_15_gram225_run32 := by decide +kernel

private def box29512_15_gram225_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram225_run32.bind (run row29512Orientation.signs 4 0x807287b1b89191b7))).map Grid.toRows)
private def box29512_15_gram225_run64 : Option (Grid 12) := box29512_15_gram225_run64Rows.map Grid.ofRows
private theorem box29512_15_gram225_run64_eq : (box29512_15_gram225_run32.bind (run row29512Orientation.signs 4 0x807287b1b89191b7)) = box29512_15_gram225_run64 := by decide +kernel

private theorem box29512_15_gram225_run : box29512_15_gram221_right.bind (run row29512Orientation.signs 68 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b797b6b58685a4a68476846184b86454a1978196816481a34096b7648761a5a6847684a284a184718461842184a084918397819481648142803280874083408140) = box29512_15_gram225_run64 :=
  run_from_eq row29512Orientation.signs 32 36 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b797b6b58685a4a68476846184b86454a1978196816481a34096b7648761a5a6847684a284a184718461842184a084918397819481648142803280874083408140 box29512_15_gram225_run0_eq (run_from_eq row29512Orientation.signs 32 4 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b7 box29512_15_gram225_run32_eq (box29512_15_gram225_run64_eq))

def box29512_15_gram225 : Tree 12 := .close 68 0x807287b1b89191b7b197b1867184708497b187b1b891b19797b6b165b52196b7b19797b67684b18452a3b89196816481534154a096b7b497648797b6b186b27661a5b165504196b797b6b58685a4a68476846184b86454a1978196816481a34096b7648761a5a6847684a284a184718461842184a084918397819481648142803280874083408140
private theorem box29512_15_gram225_checked : box29512_15_gram225.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram221_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram225_run (by decide +kernel)

def box29512_15_gram221 : Tree 12 := .split 17 0x61a5a18461846487a187a685a7847184a08276818740a28487314280834081408130 4 8 (-69212540699567) box29512_15_gram222 box29512_15_gram225
private theorem box29512_15_gram221_checked : box29512_15_gram221.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram220_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram221_run box29512_15_gram221_left_eq box29512_15_gram221_right_eq box29512_15_gram222_checked box29512_15_gram225_checked

private def box29512_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram220_right.bind (run row29512Orientation.signs 11 0xa130a084a074a685a784874075a4a784874242808130))).map Grid.toRows)
private def box29512_15_gram226_run0 : Option (Grid 12) := box29512_15_gram226_run0Rows.map Grid.ofRows
private theorem box29512_15_gram226_run0_eq : (box29512_15_gram220_right.bind (run row29512Orientation.signs 11 0xa130a084a074a685a784874075a4a784874242808130)) = box29512_15_gram226_run0 := by decide +kernel

private theorem box29512_15_gram226_run : box29512_15_gram220_right.bind (run row29512Orientation.signs 11 0xa130a084a074a685a784874075a4a784874242808130) = box29512_15_gram226_run0 :=
  box29512_15_gram226_run0_eq

private def box29512_15_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram226_run0 0 0 4 8 (-69212540699567) false).map Grid.toRows)
private def box29512_15_gram226_left : Option (Grid 12) := box29512_15_gram226_leftRows.map Grid.ofRows
private theorem box29512_15_gram226_left_eq : splitChild? row29512Orientation.signs box29512_15_gram226_run0 0 0 4 8 (-69212540699567) false = box29512_15_gram226_left := by decide +kernel

private def box29512_15_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram226_run0 0 0 4 8 (-69212540699567) true).map Grid.toRows)
private def box29512_15_gram226_right : Option (Grid 12) := box29512_15_gram226_rightRows.map Grid.ofRows
private theorem box29512_15_gram226_right_eq : splitChild? row29512Orientation.signs box29512_15_gram226_run0 0 0 4 8 (-69212540699567) true = box29512_15_gram226_right := by decide +kernel

private def box29512_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram226_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140))).map Grid.toRows)
private def box29512_15_gram227_run0 : Option (Grid 12) := box29512_15_gram227_run0Rows.map Grid.ofRows
private theorem box29512_15_gram227_run0_eq : (box29512_15_gram226_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140)) = box29512_15_gram227_run0 := by decide +kernel

private theorem box29512_15_gram227_run : box29512_15_gram226_left.bind (run row29512Orientation.signs 4 0x768161a5a1848140) = box29512_15_gram227_run0 :=
  box29512_15_gram227_run0_eq

private def box29512_15_gram227_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram227_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram227_left : Option (Grid 12) := box29512_15_gram227_leftRows.map Grid.ofRows
private theorem box29512_15_gram227_left_eq : splitChild? row29512Orientation.signs box29512_15_gram227_run0 0 0 0 8 (204200577209671) false = box29512_15_gram227_left := by decide +kernel

private def box29512_15_gram227_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram227_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram227_right : Option (Grid 12) := box29512_15_gram227_rightRows.map Grid.ofRows
private theorem box29512_15_gram227_right_eq : splitChild? row29512Orientation.signs box29512_15_gram227_run0 0 0 0 8 (204200577209671) true = box29512_15_gram227_right := by decide +kernel

private def box29512_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram227_left.bind (run row29512Orientation.signs 22 0x76b996b797b67684647276b996b797b6768497819681648161a5a18471846184918364728742428083408140))).map Grid.toRows)
private def box29512_15_gram228_run0 : Option (Grid 12) := box29512_15_gram228_run0Rows.map Grid.ofRows
private theorem box29512_15_gram228_run0_eq : (box29512_15_gram227_left.bind (run row29512Orientation.signs 22 0x76b996b797b67684647276b996b797b6768497819681648161a5a18471846184918364728742428083408140)) = box29512_15_gram228_run0 := by decide +kernel

private theorem box29512_15_gram228_run : box29512_15_gram227_left.bind (run row29512Orientation.signs 22 0x76b996b797b67684647276b996b797b6768497819681648161a5a18471846184918364728742428083408140) = box29512_15_gram228_run0 :=
  box29512_15_gram228_run0_eq

def box29512_15_gram228 : Tree 12 := .close 22 0x76b996b797b67684647276b996b797b6768497819681648161a5a18471846184918364728742428083408140
private theorem box29512_15_gram228_checked : box29512_15_gram228.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram227_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram228_run (by decide +kernel)

private def box29512_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram227_right.bind (run row29512Orientation.signs 32 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b16576849681648185415041b09896b7b586b18685a47684618475a154a1978194816481943061a5a784a18471846184a084b86491839083647287424280874083408140))).map Grid.toRows)
private def box29512_15_gram229_run0 : Option (Grid 12) := box29512_15_gram229_run0Rows.map Grid.ofRows
private theorem box29512_15_gram229_run0_eq : (box29512_15_gram227_right.bind (run row29512Orientation.signs 32 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b16576849681648185415041b09896b7b586b18685a47684618475a154a1978194816481943061a5a784a18471846184a084b86491839083647287424280874083408140)) = box29512_15_gram229_run0 := by decide +kernel

private def box29512_15_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram229_run0.bind (run row29512Orientation.signs 32 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b1657684))).map Grid.toRows)
private def box29512_15_gram229_run32 : Option (Grid 12) := box29512_15_gram229_run32Rows.map Grid.ofRows
private theorem box29512_15_gram229_run32_eq : (box29512_15_gram229_run0.bind (run row29512Orientation.signs 32 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b1657684)) = box29512_15_gram229_run32 := by decide +kernel

private def box29512_15_gram229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram229_run32.bind (run row29512Orientation.signs 13 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186))).map Grid.toRows)
private def box29512_15_gram229_run64 : Option (Grid 12) := box29512_15_gram229_run64Rows.map Grid.ofRows
private theorem box29512_15_gram229_run64_eq : (box29512_15_gram229_run32.bind (run row29512Orientation.signs 13 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186)) = box29512_15_gram229_run64 := by decide +kernel

private theorem box29512_15_gram229_run : box29512_15_gram227_right.bind (run row29512Orientation.signs 77 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b16576849681648185415041b09896b7b586b18685a47684618475a154a1978194816481943061a5a784a18471846184a084b86491839083647287424280874083408140) = box29512_15_gram229_run64 :=
  run_from_eq row29512Orientation.signs 32 45 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b16576849681648185415041b09896b7b586b18685a47684618475a154a1978194816481943061a5a784a18471846184a084b86491839083647287424280874083408140 box29512_15_gram229_run0_eq (run_from_eq row29512Orientation.signs 32 13 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b1657684 box29512_15_gram229_run32_eq (box29512_15_gram229_run64_eq))

def box29512_15_gram229 : Tree 12 := .close 77 0xb871874171b991b7b186718487b1b891b186b891b19797b6b186b89196b7b19797b6b165b194b184b891b57096b7b49797b6b094b18496b7b49797b696b797b67684758496b7648797b6b186b891504154a096b797b6b16576849681648185415041b09896b7b586b18685a47684618475a154a1978194816481943061a5a784a18471846184a084b86491839083647287424280874083408140
private theorem box29512_15_gram229_checked : box29512_15_gram229.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram227_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram229_run (by decide +kernel)

def box29512_15_gram227 : Tree 12 := .split 4 0x768161a5a1848140 0 8 (204200577209671) box29512_15_gram228 box29512_15_gram229
private theorem box29512_15_gram227_checked : box29512_15_gram227.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram226_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram227_run box29512_15_gram227_left_eq box29512_15_gram227_right_eq box29512_15_gram228_checked box29512_15_gram229_checked

private def box29512_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram226_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a18471849183874083408140))).map Grid.toRows)
private def box29512_15_gram230_run0 : Option (Grid 12) := box29512_15_gram230_run0Rows.map Grid.ofRows
private theorem box29512_15_gram230_run0_eq : (box29512_15_gram226_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a18471849183874083408140)) = box29512_15_gram230_run0 := by decide +kernel

private theorem box29512_15_gram230_run : box29512_15_gram226_right.bind (run row29512Orientation.signs 10 0x61846487768161a5a18471849183874083408140) = box29512_15_gram230_run0 :=
  box29512_15_gram230_run0_eq

private def box29512_15_gram230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram230_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram230_left : Option (Grid 12) := box29512_15_gram230_leftRows.map Grid.ofRows
private theorem box29512_15_gram230_left_eq : splitChild? row29512Orientation.signs box29512_15_gram230_run0 0 0 0 8 (204200577209671) false = box29512_15_gram230_left := by decide +kernel

private def box29512_15_gram230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram230_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram230_right : Option (Grid 12) := box29512_15_gram230_rightRows.map Grid.ofRows
private theorem box29512_15_gram230_right_eq : splitChild? row29512Orientation.signs box29512_15_gram230_run0 0 0 0 8 (204200577209671) true = box29512_15_gram230_right := by decide +kernel

private def box29512_15_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram230_left.bind (run row29512Orientation.signs 23 0x867176b996b797b6768497819681648196b761a57684a18471846184918364728742978164814280874083408140))).map Grid.toRows)
private def box29512_15_gram231_run0 : Option (Grid 12) := box29512_15_gram231_run0Rows.map Grid.ofRows
private theorem box29512_15_gram231_run0_eq : (box29512_15_gram230_left.bind (run row29512Orientation.signs 23 0x867176b996b797b6768497819681648196b761a57684a18471846184918364728742978164814280874083408140)) = box29512_15_gram231_run0 := by decide +kernel

private theorem box29512_15_gram231_run : box29512_15_gram230_left.bind (run row29512Orientation.signs 23 0x867176b996b797b6768497819681648196b761a57684a18471846184918364728742978164814280874083408140) = box29512_15_gram231_run0 :=
  box29512_15_gram231_run0_eq

def box29512_15_gram231 : Tree 12 := .close 23 0x867176b996b797b6768497819681648196b761a57684a18471846184918364728742978164814280874083408140
private theorem box29512_15_gram231_checked : box29512_15_gram231.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram230_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram231_run (by decide +kernel)

private def box29512_15_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram230_right.bind (run row29512Orientation.signs 32 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891534196b7b49797b6b16596b7b586b27685a4768454a19781968194816481a34061a5a284a184718461842184b864918321836472874264814280328083408140))).map Grid.toRows)
private def box29512_15_gram232_run0 : Option (Grid 12) := box29512_15_gram232_run0Rows.map Grid.ofRows
private theorem box29512_15_gram232_run0_eq : (box29512_15_gram230_right.bind (run row29512Orientation.signs 32 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891534196b7b49797b6b16596b7b586b27685a4768454a19781968194816481a34061a5a284a184718461842184b864918321836472874264814280328083408140)) = box29512_15_gram232_run0 := by decide +kernel

private def box29512_15_gram232_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram232_run0.bind (run row29512Orientation.signs 32 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891))).map Grid.toRows)
private def box29512_15_gram232_run32 : Option (Grid 12) := box29512_15_gram232_run32Rows.map Grid.ofRows
private theorem box29512_15_gram232_run32_eq : (box29512_15_gram232_run0.bind (run row29512Orientation.signs 32 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891)) = box29512_15_gram232_run32 := by decide +kernel

private def box29512_15_gram232_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram232_run32.bind (run row29512Orientation.signs 2 0x87618740))).map Grid.toRows)
private def box29512_15_gram232_run64 : Option (Grid 12) := box29512_15_gram232_run64Rows.map Grid.ofRows
private theorem box29512_15_gram232_run64_eq : (box29512_15_gram232_run32.bind (run row29512Orientation.signs 2 0x87618740)) = box29512_15_gram232_run64 := by decide +kernel

private theorem box29512_15_gram232_run : box29512_15_gram230_right.bind (run row29512Orientation.signs 66 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891534196b7b49797b6b16596b7b586b27685a4768454a19781968194816481a34061a5a284a184718461842184b864918321836472874264814280328083408140) = box29512_15_gram232_run64 :=
  run_from_eq row29512Orientation.signs 32 34 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891534196b7b49797b6b16596b7b586b27685a4768454a19781968194816481a34061a5a284a184718461842184b864918321836472874264814280328083408140 box29512_15_gram232_run0_eq (run_from_eq row29512Orientation.signs 32 2 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891 box29512_15_gram232_run32_eq (box29512_15_gram232_run64_eq))

def box29512_15_gram232 : Tree 12 := .close 66 0x8761874076b996b761b7b19797b6b1867684718464727062b89187919681648176b996b7b19797b6b1657684618460846472b52176b996b7b19797b6b184b17452a3b891534196b7b49797b6b16596b7b586b27685a4768454a19781968194816481a34061a5a284a184718461842184b864918321836472874264814280328083408140
private theorem box29512_15_gram232_checked : box29512_15_gram232.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram230_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram232_run (by decide +kernel)

def box29512_15_gram230 : Tree 12 := .split 10 0x61846487768161a5a18471849183874083408140 0 8 (204200577209671) box29512_15_gram231 box29512_15_gram232
private theorem box29512_15_gram230_checked : box29512_15_gram230.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram226_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram230_run box29512_15_gram230_left_eq box29512_15_gram230_right_eq box29512_15_gram231_checked box29512_15_gram232_checked

def box29512_15_gram226 : Tree 12 := .split 11 0xa130a084a074a685a784874075a4a784874242808130 4 8 (-69212540699567) box29512_15_gram227 box29512_15_gram230
private theorem box29512_15_gram226_checked : box29512_15_gram226.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram220_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram226_run box29512_15_gram226_left_eq box29512_15_gram226_right_eq box29512_15_gram227_checked box29512_15_gram230_checked

def box29512_15_gram220 : Tree 12 := .split 0 0x0 0 8 (198702296769904) box29512_15_gram221 box29512_15_gram226
private theorem box29512_15_gram220_checked : box29512_15_gram220.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram219_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram220_run box29512_15_gram220_left_eq box29512_15_gram220_right_eq box29512_15_gram221_checked box29512_15_gram226_checked

private def box29512_15_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram219_right.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_15_gram233_run0 : Option (Grid 12) := box29512_15_gram233_run0Rows.map Grid.ofRows
private theorem box29512_15_gram233_run0_eq : (box29512_15_gram219_right.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_15_gram233_run0 := by decide +kernel

private theorem box29512_15_gram233_run : box29512_15_gram219_right.bind (run row29512Orientation.signs 2 0x87424280) = box29512_15_gram233_run0 :=
  box29512_15_gram233_run0_eq

private def box29512_15_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram233_run0 0 0 0 8 (198702296769904) false).map Grid.toRows)
private def box29512_15_gram233_left : Option (Grid 12) := box29512_15_gram233_leftRows.map Grid.ofRows
private theorem box29512_15_gram233_left_eq : splitChild? row29512Orientation.signs box29512_15_gram233_run0 0 0 0 8 (198702296769904) false = box29512_15_gram233_left := by decide +kernel

private def box29512_15_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram233_run0 0 0 0 8 (198702296769904) true).map Grid.toRows)
private def box29512_15_gram233_right : Option (Grid 12) := box29512_15_gram233_rightRows.map Grid.ofRows
private theorem box29512_15_gram233_right_eq : splitChild? row29512Orientation.signs box29512_15_gram233_run0 0 0 0 8 (198702296769904) true = box29512_15_gram233_right := by decide +kernel

private def box29512_15_gram234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram233_left.bind (run row29512Orientation.signs 13 0x61a5a184618485a36487a187a784718476818740834081408130))).map Grid.toRows)
private def box29512_15_gram234_run0 : Option (Grid 12) := box29512_15_gram234_run0Rows.map Grid.ofRows
private theorem box29512_15_gram234_run0_eq : (box29512_15_gram233_left.bind (run row29512Orientation.signs 13 0x61a5a184618485a36487a187a784718476818740834081408130)) = box29512_15_gram234_run0 := by decide +kernel

private theorem box29512_15_gram234_run : box29512_15_gram233_left.bind (run row29512Orientation.signs 13 0x61a5a184618485a36487a187a784718476818740834081408130) = box29512_15_gram234_run0 :=
  box29512_15_gram234_run0_eq

private def box29512_15_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram234_run0 0 0 4 8 (-57973635343577) false).map Grid.toRows)
private def box29512_15_gram234_left : Option (Grid 12) := box29512_15_gram234_leftRows.map Grid.ofRows
private theorem box29512_15_gram234_left_eq : splitChild? row29512Orientation.signs box29512_15_gram234_run0 0 0 4 8 (-57973635343577) false = box29512_15_gram234_left := by decide +kernel

private def box29512_15_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram234_run0 0 0 4 8 (-57973635343577) true).map Grid.toRows)
private def box29512_15_gram234_right : Option (Grid 12) := box29512_15_gram234_rightRows.map Grid.ofRows
private theorem box29512_15_gram234_right_eq : splitChild? row29512Orientation.signs box29512_15_gram234_run0 0 0 4 8 (-57973635343577) true = box29512_15_gram234_right := by decide +kernel

private def box29512_15_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram234_left.bind (run row29512Orientation.signs 32 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497648797b6b586b186b16585a46184b86454a197819681768196b76487b58661a5a6847684a284a184718461842184918390839781948164814280328083408140))).map Grid.toRows)
private def box29512_15_gram235_run0 : Option (Grid 12) := box29512_15_gram235_run0Rows.map Grid.ofRows
private theorem box29512_15_gram235_run0_eq : (box29512_15_gram234_left.bind (run row29512Orientation.signs 32 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497648797b6b586b186b16585a46184b86454a197819681768196b76487b58661a5a6847684a284a184718461842184918390839781948164814280328083408140)) = box29512_15_gram235_run0 := by decide +kernel

private def box29512_15_gram235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram235_run0.bind (run row29512Orientation.signs 21 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497))).map Grid.toRows)
private def box29512_15_gram235_run32 : Option (Grid 12) := box29512_15_gram235_run32Rows.map Grid.ofRows
private theorem box29512_15_gram235_run32_eq : (box29512_15_gram235_run0.bind (run row29512Orientation.signs 21 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497)) = box29512_15_gram235_run32 := by decide +kernel

private theorem box29512_15_gram235_run : box29512_15_gram234_left.bind (run row29512Orientation.signs 53 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497648797b6b586b186b16585a46184b86454a197819681768196b76487b58661a5a6847684a284a184718461842184918390839781948164814280328083408140) = box29512_15_gram235_run32 :=
  run_from_eq row29512Orientation.signs 32 21 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497648797b6b586b186b16585a46184b86454a197819681768196b76487b58661a5a6847684a284a184718461842184918390839781948164814280328083408140 box29512_15_gram235_run0_eq (box29512_15_gram235_run32_eq)

def box29512_15_gram235 : Tree 12 := .close 53 0x903191b7b1656184b521b197648797b6b276b1657684b18452a39143b891968194816481534196b7b497648797b6b586b186b16585a46184b86454a197819681768196b76487b58661a5a6847684a284a184718461842184918390839781948164814280328083408140
private theorem box29512_15_gram235_checked : box29512_15_gram235.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram234_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram235_run (by decide +kernel)

private def box29512_15_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram234_right.bind (run row29512Orientation.signs 32 0x76b996b797b676849781968176b996b7648797b686a4768461849143978196819481648196b7648761a5a6847684a18471846184918397816481874083408140))).map Grid.toRows)
private def box29512_15_gram236_run0 : Option (Grid 12) := box29512_15_gram236_run0Rows.map Grid.ofRows
private theorem box29512_15_gram236_run0_eq : (box29512_15_gram234_right.bind (run row29512Orientation.signs 32 0x76b996b797b676849781968176b996b7648797b686a4768461849143978196819481648196b7648761a5a6847684a18471846184918397816481874083408140)) = box29512_15_gram236_run0 := by decide +kernel

private theorem box29512_15_gram236_run : box29512_15_gram234_right.bind (run row29512Orientation.signs 32 0x76b996b797b676849781968176b996b7648797b686a4768461849143978196819481648196b7648761a5a6847684a18471846184918397816481874083408140) = box29512_15_gram236_run0 :=
  box29512_15_gram236_run0_eq

def box29512_15_gram236 : Tree 12 := .close 32 0x76b996b797b676849781968176b996b7648797b686a4768461849143978196819481648196b7648761a5a6847684a18471846184918397816481874083408140
private theorem box29512_15_gram236_checked : box29512_15_gram236.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram234_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram236_run (by decide +kernel)

def box29512_15_gram234 : Tree 12 := .split 13 0x61a5a184618485a36487a187a784718476818740834081408130 4 8 (-57973635343577) box29512_15_gram235 box29512_15_gram236
private theorem box29512_15_gram234_checked : box29512_15_gram234.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram233_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram234_run box29512_15_gram234_left_eq box29512_15_gram234_right_eq box29512_15_gram235_checked box29512_15_gram236_checked

private def box29512_15_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram233_right.bind (run row29512Orientation.signs 9 0xa130a084a082a284a2534280328087408130))).map Grid.toRows)
private def box29512_15_gram237_run0 : Option (Grid 12) := box29512_15_gram237_run0Rows.map Grid.ofRows
private theorem box29512_15_gram237_run0_eq : (box29512_15_gram233_right.bind (run row29512Orientation.signs 9 0xa130a084a082a284a2534280328087408130)) = box29512_15_gram237_run0 := by decide +kernel

private theorem box29512_15_gram237_run : box29512_15_gram233_right.bind (run row29512Orientation.signs 9 0xa130a084a082a284a2534280328087408130) = box29512_15_gram237_run0 :=
  box29512_15_gram237_run0_eq

private def box29512_15_gram237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram237_run0 0 0 4 8 (-57973635343577) false).map Grid.toRows)
private def box29512_15_gram237_left : Option (Grid 12) := box29512_15_gram237_leftRows.map Grid.ofRows
private theorem box29512_15_gram237_left_eq : splitChild? row29512Orientation.signs box29512_15_gram237_run0 0 0 4 8 (-57973635343577) false = box29512_15_gram237_left := by decide +kernel

private def box29512_15_gram237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram237_run0 0 0 4 8 (-57973635343577) true).map Grid.toRows)
private def box29512_15_gram237_right : Option (Grid 12) := box29512_15_gram237_rightRows.map Grid.ofRows
private theorem box29512_15_gram237_right_eq : splitChild? row29512Orientation.signs box29512_15_gram237_run0 0 0 4 8 (-57973635343577) true = box29512_15_gram237_right := by decide +kernel

private def box29512_15_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram237_left.bind (run row29512Orientation.signs 8 0x6487768161a5a1847184918383408140))).map Grid.toRows)
private def box29512_15_gram238_run0 : Option (Grid 12) := box29512_15_gram238_run0Rows.map Grid.ofRows
private theorem box29512_15_gram238_run0_eq : (box29512_15_gram237_left.bind (run row29512Orientation.signs 8 0x6487768161a5a1847184918383408140)) = box29512_15_gram238_run0 := by decide +kernel

private theorem box29512_15_gram238_run : box29512_15_gram237_left.bind (run row29512Orientation.signs 8 0x6487768161a5a1847184918383408140) = box29512_15_gram238_run0 :=
  box29512_15_gram238_run0_eq

private def box29512_15_gram238_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram238_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram238_left : Option (Grid 12) := box29512_15_gram238_leftRows.map Grid.ofRows
private theorem box29512_15_gram238_left_eq : splitChild? row29512Orientation.signs box29512_15_gram238_run0 0 0 0 8 (204200577209671) false = box29512_15_gram238_left := by decide +kernel

private def box29512_15_gram238_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram238_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram238_right : Option (Grid 12) := box29512_15_gram238_rightRows.map Grid.ofRows
private theorem box29512_15_gram238_right_eq : splitChild? row29512Orientation.signs box29512_15_gram238_run0 0 0 0 8 (204200577209671) true = box29512_15_gram238_right := by decide +kernel

private def box29512_15_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram238_left.bind (run row29512Orientation.signs 24 0x876176b996b797b6768497819681648196b7648761a5a6847684a1847184618491838742978164814280874083408140))).map Grid.toRows)
private def box29512_15_gram239_run0 : Option (Grid 12) := box29512_15_gram239_run0Rows.map Grid.ofRows
private theorem box29512_15_gram239_run0_eq : (box29512_15_gram238_left.bind (run row29512Orientation.signs 24 0x876176b996b797b6768497819681648196b7648761a5a6847684a1847184618491838742978164814280874083408140)) = box29512_15_gram239_run0 := by decide +kernel

private theorem box29512_15_gram239_run : box29512_15_gram238_left.bind (run row29512Orientation.signs 24 0x876176b996b797b6768497819681648196b7648761a5a6847684a1847184618491838742978164814280874083408140) = box29512_15_gram239_run0 :=
  box29512_15_gram239_run0_eq

def box29512_15_gram239 : Tree 12 := .close 24 0x876176b996b797b6768497819681648196b7648761a5a6847684a1847184618491838742978164814280874083408140
private theorem box29512_15_gram239_checked : box29512_15_gram239.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram238_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram239_run (by decide +kernel)

private def box29512_15_gram240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram238_right.bind (run row29512Orientation.signs 32 0x8761874076b996b797b6768461846472706276b996b797b6968176b996b797b676846184608497819681648196b7648761a57684a1847184618491836472874297816481428083408140))).map Grid.toRows)
private def box29512_15_gram240_run0 : Option (Grid 12) := box29512_15_gram240_run0Rows.map Grid.ofRows
private theorem box29512_15_gram240_run0_eq : (box29512_15_gram238_right.bind (run row29512Orientation.signs 32 0x8761874076b996b797b6768461846472706276b996b797b6968176b996b797b676846184608497819681648196b7648761a57684a1847184618491836472874297816481428083408140)) = box29512_15_gram240_run0 := by decide +kernel

private def box29512_15_gram240_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram240_run0.bind (run row29512Orientation.signs 5 0x8761874076b996b797b6))).map Grid.toRows)
private def box29512_15_gram240_run32 : Option (Grid 12) := box29512_15_gram240_run32Rows.map Grid.ofRows
private theorem box29512_15_gram240_run32_eq : (box29512_15_gram240_run0.bind (run row29512Orientation.signs 5 0x8761874076b996b797b6)) = box29512_15_gram240_run32 := by decide +kernel

private theorem box29512_15_gram240_run : box29512_15_gram238_right.bind (run row29512Orientation.signs 37 0x8761874076b996b797b6768461846472706276b996b797b6968176b996b797b676846184608497819681648196b7648761a57684a1847184618491836472874297816481428083408140) = box29512_15_gram240_run32 :=
  run_from_eq row29512Orientation.signs 32 5 0x8761874076b996b797b6768461846472706276b996b797b6968176b996b797b676846184608497819681648196b7648761a57684a1847184618491836472874297816481428083408140 box29512_15_gram240_run0_eq (box29512_15_gram240_run32_eq)

def box29512_15_gram240 : Tree 12 := .close 37 0x8761874076b996b797b6768461846472706276b996b797b6968176b996b797b676846184608497819681648196b7648761a57684a1847184618491836472874297816481428083408140
private theorem box29512_15_gram240_checked : box29512_15_gram240.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram238_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram240_run (by decide +kernel)

def box29512_15_gram238 : Tree 12 := .split 8 0x6487768161a5a1847184918383408140 0 8 (204200577209671) box29512_15_gram239 box29512_15_gram240
private theorem box29512_15_gram238_checked : box29512_15_gram238.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram237_left = true :=
  Tree.checkToFrom_split_eq box29512_15_gram238_run box29512_15_gram238_left_eq box29512_15_gram238_right_eq box29512_15_gram239_checked box29512_15_gram240_checked

private def box29512_15_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram237_right.bind (run row29512Orientation.signs 8 0x61846487768161a5a184718487408140))).map Grid.toRows)
private def box29512_15_gram241_run0 : Option (Grid 12) := box29512_15_gram241_run0Rows.map Grid.ofRows
private theorem box29512_15_gram241_run0_eq : (box29512_15_gram237_right.bind (run row29512Orientation.signs 8 0x61846487768161a5a184718487408140)) = box29512_15_gram241_run0 := by decide +kernel

private theorem box29512_15_gram241_run : box29512_15_gram237_right.bind (run row29512Orientation.signs 8 0x61846487768161a5a184718487408140) = box29512_15_gram241_run0 :=
  box29512_15_gram241_run0_eq

private def box29512_15_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram241_run0 0 0 0 8 (204200577209671) false).map Grid.toRows)
private def box29512_15_gram241_left : Option (Grid 12) := box29512_15_gram241_leftRows.map Grid.ofRows
private theorem box29512_15_gram241_left_eq : splitChild? row29512Orientation.signs box29512_15_gram241_run0 0 0 0 8 (204200577209671) false = box29512_15_gram241_left := by decide +kernel

private def box29512_15_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_15_gram241_run0 0 0 0 8 (204200577209671) true).map Grid.toRows)
private def box29512_15_gram241_right : Option (Grid 12) := box29512_15_gram241_rightRows.map Grid.ofRows
private theorem box29512_15_gram241_right_eq : splitChild? row29512Orientation.signs box29512_15_gram241_run0 0 0 0 8 (204200577209671) true = box29512_15_gram241_right := by decide +kernel

private def box29512_15_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram241_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b761a5a1847184918397817681874083408140))).map Grid.toRows)
private def box29512_15_gram242_run0 : Option (Grid 12) := box29512_15_gram242_run0Rows.map Grid.ofRows
private theorem box29512_15_gram242_run0_eq : (box29512_15_gram241_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b761a5a1847184918397817681874083408140)) = box29512_15_gram242_run0 := by decide +kernel

private theorem box29512_15_gram242_run : box29512_15_gram241_left.bind (run row29512Orientation.signs 17 0x76b996b797b6768497819681648196b761a5a1847184918397817681874083408140) = box29512_15_gram242_run0 :=
  box29512_15_gram242_run0_eq

def box29512_15_gram242 : Tree 12 := .close 17 0x76b996b797b6768497819681648196b761a5a1847184918397817681874083408140
private theorem box29512_15_gram242_checked : box29512_15_gram242.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram241_left = true :=
  Tree.checkToFrom_close_eq box29512_15_gram242_run (by decide +kernel)

private def box29512_15_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_15_gram241_right.bind (run row29512Orientation.signs 29 0x8671874076b996b797b676846472706276b996b797b6768497819681648196b761a57684a1847184618460849183874297816481428083408140))).map Grid.toRows)
private def box29512_15_gram243_run0 : Option (Grid 12) := box29512_15_gram243_run0Rows.map Grid.ofRows
private theorem box29512_15_gram243_run0_eq : (box29512_15_gram241_right.bind (run row29512Orientation.signs 29 0x8671874076b996b797b676846472706276b996b797b6768497819681648196b761a57684a1847184618460849183874297816481428083408140)) = box29512_15_gram243_run0 := by decide +kernel

private theorem box29512_15_gram243_run : box29512_15_gram241_right.bind (run row29512Orientation.signs 29 0x8671874076b996b797b676846472706276b996b797b6768497819681648196b761a57684a1847184618460849183874297816481428083408140) = box29512_15_gram243_run0 :=
  box29512_15_gram243_run0_eq

def box29512_15_gram243 : Tree 12 := .close 29 0x8671874076b996b797b676846472706276b996b797b6768497819681648196b761a57684a1847184618460849183874297816481428083408140
private theorem box29512_15_gram243_checked : box29512_15_gram243.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram241_right = true :=
  Tree.checkToFrom_close_eq box29512_15_gram243_run (by decide +kernel)

def box29512_15_gram241 : Tree 12 := .split 8 0x61846487768161a5a184718487408140 0 8 (204200577209671) box29512_15_gram242 box29512_15_gram243
private theorem box29512_15_gram241_checked : box29512_15_gram241.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram237_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram241_run box29512_15_gram241_left_eq box29512_15_gram241_right_eq box29512_15_gram242_checked box29512_15_gram243_checked

def box29512_15_gram237 : Tree 12 := .split 9 0xa130a084a082a284a2534280328087408130 4 8 (-57973635343577) box29512_15_gram238 box29512_15_gram241
private theorem box29512_15_gram237_checked : box29512_15_gram237.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram233_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram237_run box29512_15_gram237_left_eq box29512_15_gram237_right_eq box29512_15_gram238_checked box29512_15_gram241_checked

def box29512_15_gram233 : Tree 12 := .split 2 0x87424280 0 8 (198702296769904) box29512_15_gram234 box29512_15_gram237
private theorem box29512_15_gram233_checked : box29512_15_gram233.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram219_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram233_run box29512_15_gram233_left_eq box29512_15_gram233_right_eq box29512_15_gram234_checked box29512_15_gram237_checked

def box29512_15_gram219 : Tree 12 := .split 1 0x8320 4 8 (-63593088021572) box29512_15_gram220 box29512_15_gram233
theorem box29512_15_gram219_checked : box29512_15_gram219.checkToFrom row29512Orientation.signs (fun _ => false) box29512_15_gram211_right = true :=
  Tree.checkToFrom_split_eq box29512_15_gram219_run box29512_15_gram219_left_eq box29512_15_gram219_right_eq box29512_15_gram220_checked box29512_15_gram233_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
