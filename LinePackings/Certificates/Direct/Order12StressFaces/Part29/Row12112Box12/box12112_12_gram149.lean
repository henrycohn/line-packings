module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box12.Bounds

/-! # Gram checks for row 12112 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_12_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram131_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132))).map Grid.toRows)
private def box12112_12_gram149_run0 : Option (Grid 12) := box12112_12_gram149_run0Rows.map Grid.ofRows
private theorem box12112_12_gram149_run0_eq : (box12112_12_gram131_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132)) = box12112_12_gram149_run0 := by decide +kernel

private theorem box12112_12_gram149_run : box12112_12_gram131_right.bind (run row12112Orientation.signs 6 0x756376835163516265326132) = box12112_12_gram149_run0 :=
  box12112_12_gram149_run0_eq

private def box12112_12_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram149_run0 0 0 2 8 (-182923577977627) false).map Grid.toRows)
private def box12112_12_gram149_left : Option (Grid 12) := box12112_12_gram149_leftRows.map Grid.ofRows
private theorem box12112_12_gram149_left_eq : splitChild? row12112Orientation.signs box12112_12_gram149_run0 0 0 2 8 (-182923577977627) false = box12112_12_gram149_left := by decide +kernel

private def box12112_12_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram149_run0 0 0 2 8 (-182923577977627) true).map Grid.toRows)
private def box12112_12_gram149_right : Option (Grid 12) := box12112_12_gram149_rightRows.map Grid.ofRows
private theorem box12112_12_gram149_right_eq : splitChild? row12112Orientation.signs box12112_12_gram149_run0 0 0 2 8 (-182923577977627) true = box12112_12_gram149_right := by decide +kernel

private def box12112_12_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram149_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_12_gram150_run0 : Option (Grid 12) := box12112_12_gram150_run0Rows.map Grid.ofRows
private theorem box12112_12_gram150_run0_eq : (box12112_12_gram149_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_12_gram150_run0 := by decide +kernel

private theorem box12112_12_gram150_run : box12112_12_gram149_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_12_gram150_run0 :=
  box12112_12_gram150_run0_eq

def box12112_12_gram150 : Tree 12 := .close 1 0x8120
private theorem box12112_12_gram150_checked : box12112_12_gram150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram149_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram150_run (by decide +kernel)

private def box12112_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram149_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_12_gram151_run0 : Option (Grid 12) := box12112_12_gram151_run0Rows.map Grid.ofRows
private theorem box12112_12_gram151_run0_eq : (box12112_12_gram149_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_12_gram151_run0 := by decide +kernel

private theorem box12112_12_gram151_run : box12112_12_gram149_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_12_gram151_run0 :=
  box12112_12_gram151_run0_eq

private def box12112_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram151_run0 0 0 2 3 (33918302274027) false).map Grid.toRows)
private def box12112_12_gram151_left : Option (Grid 12) := box12112_12_gram151_leftRows.map Grid.ofRows
private theorem box12112_12_gram151_left_eq : splitChild? row12112Orientation.signs box12112_12_gram151_run0 0 0 2 3 (33918302274027) false = box12112_12_gram151_left := by decide +kernel

private def box12112_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram151_run0 0 0 2 3 (33918302274027) true).map Grid.toRows)
private def box12112_12_gram151_right : Option (Grid 12) := box12112_12_gram151_rightRows.map Grid.ofRows
private theorem box12112_12_gram151_right_eq : splitChild? row12112Orientation.signs box12112_12_gram151_run0 0 0 2 3 (33918302274027) true = box12112_12_gram151_right := by decide +kernel

private def box12112_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram151_left.bind (run row12112Orientation.signs 4 0x4210728351322130))).map Grid.toRows)
private def box12112_12_gram152_run0 : Option (Grid 12) := box12112_12_gram152_run0Rows.map Grid.ofRows
private theorem box12112_12_gram152_run0_eq : (box12112_12_gram151_left.bind (run row12112Orientation.signs 4 0x4210728351322130)) = box12112_12_gram152_run0 := by decide +kernel

private theorem box12112_12_gram152_run : box12112_12_gram151_left.bind (run row12112Orientation.signs 4 0x4210728351322130) = box12112_12_gram152_run0 :=
  box12112_12_gram152_run0_eq

private def box12112_12_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram152_run0 0 0 3 6 (2293395587369) false).map Grid.toRows)
private def box12112_12_gram152_left : Option (Grid 12) := box12112_12_gram152_leftRows.map Grid.ofRows
private theorem box12112_12_gram152_left_eq : splitChild? row12112Orientation.signs box12112_12_gram152_run0 0 0 3 6 (2293395587369) false = box12112_12_gram152_left := by decide +kernel

private def box12112_12_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram152_run0 0 0 3 6 (2293395587369) true).map Grid.toRows)
private def box12112_12_gram152_right : Option (Grid 12) := box12112_12_gram152_rightRows.map Grid.ofRows
private theorem box12112_12_gram152_right_eq : splitChild? row12112Orientation.signs box12112_12_gram152_run0 0 0 3 6 (2293395587369) true = box12112_12_gram152_right := by decide +kernel

private def box12112_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram152_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032))).map Grid.toRows)
private def box12112_12_gram153_run0 : Option (Grid 12) := box12112_12_gram153_run0Rows.map Grid.ofRows
private theorem box12112_12_gram153_run0_eq : (box12112_12_gram152_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032)) = box12112_12_gram153_run0 := by decide +kernel

private theorem box12112_12_gram153_run : box12112_12_gram152_left.bind (run row12112Orientation.signs 8 0xb387b863516350628632653261326032) = box12112_12_gram153_run0 :=
  box12112_12_gram153_run0_eq

private def box12112_12_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram153_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram153_left : Option (Grid 12) := box12112_12_gram153_leftRows.map Grid.ofRows
private theorem box12112_12_gram153_left_eq : splitChild? row12112Orientation.signs box12112_12_gram153_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram153_left := by decide +kernel

private def box12112_12_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram153_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram153_right : Option (Grid 12) := box12112_12_gram153_rightRows.map Grid.ofRows
private theorem box12112_12_gram153_right_eq : splitChild? row12112Orientation.signs box12112_12_gram153_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram153_right := by decide +kernel

private def box12112_12_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram153_left.bind (run row12112Orientation.signs 32 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a8759365b2639582b372713270329271a721a2857285b165a1947563b2635163917265327132b38792867285768375837283b8637563865353825082863281328032))).map Grid.toRows)
private def box12112_12_gram154_run0 : Option (Grid 12) := box12112_12_gram154_run0Rows.map Grid.ofRows
private theorem box12112_12_gram154_run0_eq : (box12112_12_gram153_left.bind (run row12112Orientation.signs 32 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a8759365b2639582b372713270329271a721a2857285b165a1947563b2635163917265327132b38792867285768375837283b8637563865353825082863281328032)) = box12112_12_gram154_run0 := by decide +kernel

private def box12112_12_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram154_run0.bind (run row12112Orientation.signs 32 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a875))).map Grid.toRows)
private def box12112_12_gram154_run32 : Option (Grid 12) := box12112_12_gram154_run32Rows.map Grid.ofRows
private theorem box12112_12_gram154_run32_eq : (box12112_12_gram154_run0.bind (run row12112Orientation.signs 32 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a875)) = box12112_12_gram154_run32 := by decide +kernel

private def box12112_12_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram154_run32.bind (run row12112Orientation.signs 26 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721))).map Grid.toRows)
private def box12112_12_gram154_run64 : Option (Grid 12) := box12112_12_gram154_run64Rows.map Grid.ofRows
private theorem box12112_12_gram154_run64_eq : (box12112_12_gram154_run32.bind (run row12112Orientation.signs 26 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721)) = box12112_12_gram154_run64 := by decide +kernel

private theorem box12112_12_gram154_run : box12112_12_gram153_left.bind (run row12112Orientation.signs 90 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a8759365b2639582b372713270329271a721a2857285b165a1947563b2635163917265327132b38792867285768375837283b8637563865353825082863281328032) = box12112_12_gram154_run64 :=
  run_from_eq row12112Orientation.signs 32 58 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a8759365b2639582b372713270329271a721a2857285b165a1947563b2635163917265327132b38792867285768375837283b8637563865353825082863281328032 box12112_12_gram154_run0_eq (run_from_eq row12112Orientation.signs 32 26 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a875 box12112_12_gram154_run32_eq (box12112_12_gram154_run64_eq))

def box12112_12_gram154 : Tree 12 := .close 90 0xa273a253a7b2a3b2b372a251a321a1502150a31051baa0b8a2b7a8b5b1a5a285a1949183b863b563b263b063b372b132a051a721a150a0b8a3b7a0b7a8b5a2859365a1949183b863b563b263b0639582b082b3729271a051a721a8b59365a1949183b863b563b2639582b372a1729271a285a8759365b2639582b372713270329271a721a2857285b165a1947563b2635163917265327132b38792867285768375837283b8637563865353825082863281328032
private theorem box12112_12_gram154_checked : box12112_12_gram154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram153_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram154_run (by decide +kernel)

private def box12112_12_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram153_right.bind (run row12112Orientation.signs 19 0xb372405154bab563b263b372b263b372b263b3727285b263b37275327285b165b26375325082))).map Grid.toRows)
private def box12112_12_gram155_run0 : Option (Grid 12) := box12112_12_gram155_run0Rows.map Grid.ofRows
private theorem box12112_12_gram155_run0_eq : (box12112_12_gram153_right.bind (run row12112Orientation.signs 19 0xb372405154bab563b263b372b263b372b263b3727285b263b37275327285b165b26375325082)) = box12112_12_gram155_run0 := by decide +kernel

private theorem box12112_12_gram155_run : box12112_12_gram153_right.bind (run row12112Orientation.signs 19 0xb372405154bab563b263b372b263b372b263b3727285b263b37275327285b165b26375325082) = box12112_12_gram155_run0 :=
  box12112_12_gram155_run0_eq

private def box12112_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram155_run0 0 0 2 3 (26991205180002) false).map Grid.toRows)
private def box12112_12_gram155_left : Option (Grid 12) := box12112_12_gram155_leftRows.map Grid.ofRows
private theorem box12112_12_gram155_left_eq : splitChild? row12112Orientation.signs box12112_12_gram155_run0 0 0 2 3 (26991205180002) false = box12112_12_gram155_left := by decide +kernel

private def box12112_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram155_run0 0 0 2 3 (26991205180002) true).map Grid.toRows)
private def box12112_12_gram155_right : Option (Grid 12) := box12112_12_gram155_rightRows.map Grid.ofRows
private theorem box12112_12_gram155_right_eq : splitChild? row12112Orientation.signs box12112_12_gram155_run0 0 0 2 3 (26991205180002) true = box12112_12_gram155_right := by decide +kernel

private def box12112_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram155_left.bind (run row12112Orientation.signs 32 0x61949174918374b29362b43274327431643142314310728543b2b3727532b4327132927142514051421054ba72857283b563b26381635163b37275326532b4326132425121304310))).map Grid.toRows)
private def box12112_12_gram156_run0 : Option (Grid 12) := box12112_12_gram156_run0Rows.map Grid.ofRows
private theorem box12112_12_gram156_run0_eq : (box12112_12_gram155_left.bind (run row12112Orientation.signs 32 0x61949174918374b29362b43274327431643142314310728543b2b3727532b4327132927142514051421054ba72857283b563b26381635163b37275326532b4326132425121304310)) = box12112_12_gram156_run0 := by decide +kernel

private def box12112_12_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram156_run0.bind (run row12112Orientation.signs 4 0x61949174918374b2))).map Grid.toRows)
private def box12112_12_gram156_run32 : Option (Grid 12) := box12112_12_gram156_run32Rows.map Grid.ofRows
private theorem box12112_12_gram156_run32_eq : (box12112_12_gram156_run0.bind (run row12112Orientation.signs 4 0x61949174918374b2)) = box12112_12_gram156_run32 := by decide +kernel

private theorem box12112_12_gram156_run : box12112_12_gram155_left.bind (run row12112Orientation.signs 36 0x61949174918374b29362b43274327431643142314310728543b2b3727532b4327132927142514051421054ba72857283b563b26381635163b37275326532b4326132425121304310) = box12112_12_gram156_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x61949174918374b29362b43274327431643142314310728543b2b3727532b4327132927142514051421054ba72857283b563b26381635163b37275326532b4326132425121304310 box12112_12_gram156_run0_eq (box12112_12_gram156_run32_eq)

def box12112_12_gram156 : Tree 12 := .close 36 0x61949174918374b29362b43274327431643142314310728543b2b3727532b4327132927142514051421054ba72857283b563b26381635163b37275326532b4326132425121304310
private theorem box12112_12_gram156_checked : box12112_12_gram156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram155_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram156_run (by decide +kernel)

private def box12112_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram155_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_12_gram157_run0 : Option (Grid 12) := box12112_12_gram157_run0Rows.map Grid.ofRows
private theorem box12112_12_gram157_run0_eq : (box12112_12_gram155_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_12_gram157_run0 := by decide +kernel

private theorem box12112_12_gram157_run : box12112_12_gram155_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_12_gram157_run0 :=
  box12112_12_gram157_run0_eq

def box12112_12_gram157 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_12_gram157_checked : box12112_12_gram157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram155_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram157_run (by decide +kernel)

def box12112_12_gram155 : Tree 12 := .split 19 0xb372405154bab563b263b372b263b372b263b3727285b263b37275327285b165b26375325082 2 3 (26991205180002) box12112_12_gram156 box12112_12_gram157
private theorem box12112_12_gram155_checked : box12112_12_gram155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram153_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram155_run box12112_12_gram155_left_eq box12112_12_gram155_right_eq box12112_12_gram156_checked box12112_12_gram157_checked

def box12112_12_gram153 : Tree 12 := .split 8 0xb387b863516350628632653261326032 2 8 (-171290758699652) box12112_12_gram154 box12112_12_gram155
private theorem box12112_12_gram153_checked : box12112_12_gram153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram152_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram153_run box12112_12_gram153_left_eq box12112_12_gram153_right_eq box12112_12_gram154_checked box12112_12_gram155_checked

private def box12112_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram152_right.bind (run row12112Orientation.signs 27 0xa8b5b372b563b263b372b832b263b372b263b372b263b372b263b37271327285b1657563b263a0525163865350627632653261326032))).map Grid.toRows)
private def box12112_12_gram158_run0 : Option (Grid 12) := box12112_12_gram158_run0Rows.map Grid.ofRows
private theorem box12112_12_gram158_run0_eq : (box12112_12_gram152_right.bind (run row12112Orientation.signs 27 0xa8b5b372b563b263b372b832b263b372b263b372b263b372b263b37271327285b1657563b263a0525163865350627632653261326032)) = box12112_12_gram158_run0 := by decide +kernel

private theorem box12112_12_gram158_run : box12112_12_gram152_right.bind (run row12112Orientation.signs 27 0xa8b5b372b563b263b372b832b263b372b263b372b263b372b263b37271327285b1657563b263a0525163865350627632653261326032) = box12112_12_gram158_run0 :=
  box12112_12_gram158_run0_eq

private def box12112_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram158_run0 0 0 2 8 (-171290758699652) false).map Grid.toRows)
private def box12112_12_gram158_left : Option (Grid 12) := box12112_12_gram158_leftRows.map Grid.ofRows
private theorem box12112_12_gram158_left_eq : splitChild? row12112Orientation.signs box12112_12_gram158_run0 0 0 2 8 (-171290758699652) false = box12112_12_gram158_left := by decide +kernel

private def box12112_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_12_gram158_run0 0 0 2 8 (-171290758699652) true).map Grid.toRows)
private def box12112_12_gram158_right : Option (Grid 12) := box12112_12_gram158_rightRows.map Grid.ofRows
private theorem box12112_12_gram158_right_eq : splitChild? row12112Orientation.signs box12112_12_gram158_run0 0 0 2 8 (-171290758699652) true = box12112_12_gram158_right := by decide +kernel

private def box12112_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram158_left.bind (run row12112Orientation.signs 32 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a2857285a194b5637563b263b3729172653271324051a721a15054baa0b89286a8b5a2857285768375837283b563b2635163b06386535382b08250828062b8328632))).map Grid.toRows)
private def box12112_12_gram159_run0 : Option (Grid 12) := box12112_12_gram159_run0Rows.map Grid.ofRows
private theorem box12112_12_gram159_run0_eq : (box12112_12_gram158_left.bind (run row12112Orientation.signs 32 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a2857285a194b5637563b263b3729172653271324051a721a15054baa0b89286a8b5a2857285768375837283b563b2635163b06386535382b08250828062b8328632)) = box12112_12_gram159_run0 := by decide +kernel

private def box12112_12_gram159_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram159_run0.bind (run row12112Orientation.signs 32 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a285))).map Grid.toRows)
private def box12112_12_gram159_run32 : Option (Grid 12) := box12112_12_gram159_run32Rows.map Grid.ofRows
private theorem box12112_12_gram159_run32_eq : (box12112_12_gram159_run0.bind (run row12112Orientation.signs 32 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a285)) = box12112_12_gram159_run32 := by decide +kernel

private def box12112_12_gram159_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram159_run32.bind (run row12112Orientation.signs 3 0xba32a251a321))).map Grid.toRows)
private def box12112_12_gram159_run64 : Option (Grid 12) := box12112_12_gram159_run64Rows.map Grid.ofRows
private theorem box12112_12_gram159_run64_eq : (box12112_12_gram159_run32.bind (run row12112Orientation.signs 3 0xba32a251a321)) = box12112_12_gram159_run64 := by decide +kernel

private theorem box12112_12_gram159_run : box12112_12_gram158_left.bind (run row12112Orientation.signs 67 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a2857285a194b5637563b263b3729172653271324051a721a15054baa0b89286a8b5a2857285768375837283b563b2635163b06386535382b08250828062b8328632) = box12112_12_gram159_run64 :=
  run_from_eq row12112Orientation.signs 32 35 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a2857285a194b5637563b263b3729172653271324051a721a15054baa0b89286a8b5a2857285768375837283b563b2635163b06386535382b08250828062b8328632 box12112_12_gram159_run0_eq (run_from_eq row12112Orientation.signs 32 3 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a285 box12112_12_gram159_run32_eq (box12112_12_gram159_run64_eq))

def box12112_12_gram159 : Tree 12 := .close 67 0xba32a251a321a1502150a31051baa0b8a8b5a3b5a285b1a4a194b563b063b372a17291728062b832b432b13271324251a051a721a150431054baa2b8a0b8a3b7a8b5a7b5a2857285a194b5637563b263b3729172653271324051a721a15054baa0b89286a8b5a2857285768375837283b563b2635163b06386535382b08250828062b8328632
private theorem box12112_12_gram159_checked : box12112_12_gram159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box12112_12_gram159_run (by decide +kernel)

private def box12112_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram158_right.bind (run row12112Orientation.signs 29 0xb1a4a154b4636453b432431054bab43242314031431043b24251405154bab432b1324251431054bab563b263b372405154ba7285b563b2635082))).map Grid.toRows)
private def box12112_12_gram160_run0 : Option (Grid 12) := box12112_12_gram160_run0Rows.map Grid.ofRows
private theorem box12112_12_gram160_run0_eq : (box12112_12_gram158_right.bind (run row12112Orientation.signs 29 0xb1a4a154b4636453b432431054bab43242314031431043b24251405154bab432b1324251431054bab563b263b372405154ba7285b563b2635082)) = box12112_12_gram160_run0 := by decide +kernel

private theorem box12112_12_gram160_run : box12112_12_gram158_right.bind (run row12112Orientation.signs 29 0xb1a4a154b4636453b432431054bab43242314031431043b24251405154bab432b1324251431054bab563b263b372405154ba7285b563b2635082) = box12112_12_gram160_run0 :=
  box12112_12_gram160_run0_eq

def box12112_12_gram160 : Tree 12 := .close 29 0xb1a4a154b4636453b432431054bab43242314031431043b24251405154bab432b1324251431054bab563b263b372405154ba7285b563b2635082
private theorem box12112_12_gram160_checked : box12112_12_gram160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram158_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram160_run (by decide +kernel)

def box12112_12_gram158 : Tree 12 := .split 27 0xa8b5b372b563b263b372b832b263b372b263b372b263b372b263b37271327285b1657563b263a0525163865350627632653261326032 2 8 (-171290758699652) box12112_12_gram159 box12112_12_gram160
private theorem box12112_12_gram158_checked : box12112_12_gram158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram152_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram158_run box12112_12_gram158_left_eq box12112_12_gram158_right_eq box12112_12_gram159_checked box12112_12_gram160_checked

def box12112_12_gram152 : Tree 12 := .split 4 0x4210728351322130 3 6 (2293395587369) box12112_12_gram153 box12112_12_gram158
private theorem box12112_12_gram152_checked : box12112_12_gram152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram151_left = true :=
  Tree.checkToFrom_split_eq box12112_12_gram152_run box12112_12_gram152_left_eq box12112_12_gram152_right_eq box12112_12_gram153_checked box12112_12_gram158_checked

private def box12112_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_12_gram151_right.bind (run row12112Orientation.signs 28 0x8196619464818690648040819071903140318052703250328491439172839183718350638653936281528632813261325132603292712130))).map Grid.toRows)
private def box12112_12_gram161_run0 : Option (Grid 12) := box12112_12_gram161_run0Rows.map Grid.ofRows
private theorem box12112_12_gram161_run0_eq : (box12112_12_gram151_right.bind (run row12112Orientation.signs 28 0x8196619464818690648040819071903140318052703250328491439172839183718350638653936281528632813261325132603292712130)) = box12112_12_gram161_run0 := by decide +kernel

private theorem box12112_12_gram161_run : box12112_12_gram151_right.bind (run row12112Orientation.signs 28 0x8196619464818690648040819071903140318052703250328491439172839183718350638653936281528632813261325132603292712130) = box12112_12_gram161_run0 :=
  box12112_12_gram161_run0_eq

def box12112_12_gram161 : Tree 12 := .close 28 0x8196619464818690648040819071903140318052703250328491439172839183718350638653936281528632813261325132603292712130
private theorem box12112_12_gram161_checked : box12112_12_gram161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box12112_12_gram161_run (by decide +kernel)

def box12112_12_gram151 : Tree 12 := .split 1 0x7285 2 3 (33918302274027) box12112_12_gram152 box12112_12_gram161
private theorem box12112_12_gram151_checked : box12112_12_gram151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram149_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram151_run box12112_12_gram151_left_eq box12112_12_gram151_right_eq box12112_12_gram152_checked box12112_12_gram161_checked

def box12112_12_gram149 : Tree 12 := .split 6 0x756376835163516265326132 2 8 (-182923577977627) box12112_12_gram150 box12112_12_gram151
theorem box12112_12_gram149_checked : box12112_12_gram149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_12_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_12_gram149_run box12112_12_gram149_left_eq box12112_12_gram149_right_eq box12112_12_gram150_checked box12112_12_gram151_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
