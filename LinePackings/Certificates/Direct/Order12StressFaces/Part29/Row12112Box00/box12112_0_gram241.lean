module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box00.Bounds

/-! # Gram checks for row 12112 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_0_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram240_left.bind (run row12112Orientation.signs 2 0x86527280))).map Grid.toRows)
private def box12112_0_gram241_run0 : Option (Grid 12) := box12112_0_gram241_run0Rows.map Grid.ofRows
private theorem box12112_0_gram241_run0_eq : (box12112_0_gram240_left.bind (run row12112Orientation.signs 2 0x86527280)) = box12112_0_gram241_run0 := by decide +kernel

private theorem box12112_0_gram241_run : box12112_0_gram240_left.bind (run row12112Orientation.signs 2 0x86527280) = box12112_0_gram241_run0 :=
  box12112_0_gram241_run0_eq

private def box12112_0_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram241_run0 0 0 2 3 (45428816781313) false).map Grid.toRows)
private def box12112_0_gram241_left : Option (Grid 12) := box12112_0_gram241_leftRows.map Grid.ofRows
private theorem box12112_0_gram241_left_eq : splitChild? row12112Orientation.signs box12112_0_gram241_run0 0 0 2 3 (45428816781313) false = box12112_0_gram241_left := by decide +kernel

private def box12112_0_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram241_run0 0 0 2 3 (45428816781313) true).map Grid.toRows)
private def box12112_0_gram241_right : Option (Grid 12) := box12112_0_gram241_rightRows.map Grid.ofRows
private theorem box12112_0_gram241_right_eq : splitChild? row12112Orientation.signs box12112_0_gram241_run0 0 0 2 3 (45428816781313) true = box12112_0_gram241_right := by decide +kernel

private def box12112_0_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram241_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_0_gram242_run0 : Option (Grid 12) := box12112_0_gram242_run0Rows.map Grid.ofRows
private theorem box12112_0_gram242_run0_eq : (box12112_0_gram241_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_0_gram242_run0 := by decide +kernel

private theorem box12112_0_gram242_run : box12112_0_gram241_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_0_gram242_run0 :=
  box12112_0_gram242_run0_eq

private def box12112_0_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram242_run0 0 0 3 6 (33778390474814) false).map Grid.toRows)
private def box12112_0_gram242_left : Option (Grid 12) := box12112_0_gram242_leftRows.map Grid.ofRows
private theorem box12112_0_gram242_left_eq : splitChild? row12112Orientation.signs box12112_0_gram242_run0 0 0 3 6 (33778390474814) false = box12112_0_gram242_left := by decide +kernel

private def box12112_0_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram242_run0 0 0 3 6 (33778390474814) true).map Grid.toRows)
private def box12112_0_gram242_right : Option (Grid 12) := box12112_0_gram242_rightRows.map Grid.ofRows
private theorem box12112_0_gram242_right_eq : splitChild? row12112Orientation.signs box12112_0_gram242_run0 0 0 3 6 (33778390474814) true = box12112_0_gram242_right := by decide +kernel

private def box12112_0_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram242_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032))).map Grid.toRows)
private def box12112_0_gram243_run0 : Option (Grid 12) := box12112_0_gram243_run0Rows.map Grid.ofRows
private theorem box12112_0_gram243_run0_eq : (box12112_0_gram242_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032)) = box12112_0_gram243_run0 := by decide +kernel

private theorem box12112_0_gram243_run : box12112_0_gram242_left.bind (run row12112Orientation.signs 6 0x516386535162653261326032) = box12112_0_gram243_run0 :=
  box12112_0_gram243_run0_eq

private def box12112_0_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram243_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram243_left : Option (Grid 12) := box12112_0_gram243_leftRows.map Grid.ofRows
private theorem box12112_0_gram243_left_eq : splitChild? row12112Orientation.signs box12112_0_gram243_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram243_left := by decide +kernel

private def box12112_0_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram243_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram243_right : Option (Grid 12) := box12112_0_gram243_rightRows.map Grid.ofRows
private theorem box12112_0_gram243_right_eq : splitChild? row12112Orientation.signs box12112_0_gram243_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram243_right := by decide +kernel

private def box12112_0_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram243_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653b372863265327032758072857283b263b372753270323280538672859265b1657283b5637563b263506380628632653260323280b387768350828062b8328632))).map Grid.toRows)
private def box12112_0_gram244_run0 : Option (Grid 12) := box12112_0_gram244_run0Rows.map Grid.ofRows
private theorem box12112_0_gram244_run0_eq : (box12112_0_gram243_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653b372863265327032758072857283b263b372753270323280538672859265b1657283b5637563b263506380628632653260323280b387768350828062b8328632)) = box12112_0_gram244_run0 := by decide +kernel

private def box12112_0_gram244_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram244_run0.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653))).map Grid.toRows)
private def box12112_0_gram244_run32 : Option (Grid 12) := box12112_0_gram244_run32Rows.map Grid.ofRows
private theorem box12112_0_gram244_run32_eq : (box12112_0_gram244_run0.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653)) = box12112_0_gram244_run32 := by decide +kernel

private def box12112_0_gram244_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram244_run32.bind (run row12112Orientation.signs 19 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172))).map Grid.toRows)
private def box12112_0_gram244_run64 : Option (Grid 12) := box12112_0_gram244_run64Rows.map Grid.ofRows
private theorem box12112_0_gram244_run64_eq : (box12112_0_gram244_run32.bind (run row12112Orientation.signs 19 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172)) = box12112_0_gram244_run64 := by decide +kernel

private theorem box12112_0_gram244_run : box12112_0_gram243_left.bind (run row12112Orientation.signs 83 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653b372863265327032758072857283b263b372753270323280538672859265b1657283b5637563b263506380628632653260323280b387768350828062b8328632) = box12112_0_gram244_run64 :=
  run_from_eq row12112Orientation.signs 32 51 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653b372863265327032758072857283b263b372753270323280538672859265b1657283b5637563b263506380628632653260323280b387768350828062b8328632 box12112_0_gram244_run0_eq (run_from_eq row12112Orientation.signs 32 19 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653 box12112_0_gram244_run32_eq (box12112_0_gram244_run64_eq))

def box12112_0_gram244 : Tree 12 := .close 83 0xb1a4b432b132a132a341423143104296a3b5436564534251405154baa3b7a7b5b563b372a172b432a721428043104210a285a1949183b263b37281324051a8b572859365b873b563b2635163b3727132613251327580213054ba958653867285b563b2638653b372863265327032758072857283b263b372753270323280538672859265b1657283b5637563b263506380628632653260323280b387768350828062b8328632
private theorem box12112_0_gram244_checked : box12112_0_gram244.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram243_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram244_run (by decide +kernel)

private def box12112_0_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram243_right.bind (run row12112Orientation.signs 3 0x728575637683))).map Grid.toRows)
private def box12112_0_gram245_run0 : Option (Grid 12) := box12112_0_gram245_run0Rows.map Grid.ofRows
private theorem box12112_0_gram245_run0_eq : (box12112_0_gram243_right.bind (run row12112Orientation.signs 3 0x728575637683)) = box12112_0_gram245_run0 := by decide +kernel

private theorem box12112_0_gram245_run : box12112_0_gram243_right.bind (run row12112Orientation.signs 3 0x728575637683) = box12112_0_gram245_run0 :=
  box12112_0_gram245_run0_eq

private def box12112_0_gram245_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram245_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram245_left : Option (Grid 12) := box12112_0_gram245_leftRows.map Grid.ofRows
private theorem box12112_0_gram245_left_eq : splitChild? row12112Orientation.signs box12112_0_gram245_run0 0 0 2 3 (29519347427611) false = box12112_0_gram245_left := by decide +kernel

private def box12112_0_gram245_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram245_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram245_right : Option (Grid 12) := box12112_0_gram245_rightRows.map Grid.ofRows
private theorem box12112_0_gram245_right_eq : splitChild? row12112Orientation.signs box12112_0_gram245_run0 0 0 2 3 (29519347427611) true = box12112_0_gram245_right := by decide +kernel

private def box12112_0_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram245_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b26343b2b372425154baa3b7a8b5a7b5b873b563b263b3727285b263b163b37275327285b263b3727532728575324210728572837563b26351636532613251322130))).map Grid.toRows)
private def box12112_0_gram246_run0 : Option (Grid 12) := box12112_0_gram246_run0Rows.map Grid.ofRows
private theorem box12112_0_gram246_run0_eq : (box12112_0_gram245_left.bind (run row12112Orientation.signs 32 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b26343b2b372425154baa3b7a8b5a7b5b873b563b263b3727285b263b163b37275327285b263b3727532728575324210728572837563b26351636532613251322130)) = box12112_0_gram246_run0 := by decide +kernel

private def box12112_0_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram246_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b263))).map Grid.toRows)
private def box12112_0_gram246_run32 : Option (Grid 12) := box12112_0_gram246_run32Rows.map Grid.ofRows
private theorem box12112_0_gram246_run32_eq : (box12112_0_gram246_run0.bind (run row12112Orientation.signs 15 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b263)) = box12112_0_gram246_run32 := by decide +kernel

private theorem box12112_0_gram246_run : box12112_0_gram245_left.bind (run row12112Orientation.signs 47 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b26343b2b372425154baa3b7a8b5a7b5b873b563b263b3727285b263b163b37275327285b263b3727532728575324210728572837563b26351636532613251322130) = box12112_0_gram246_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b26343b2b372425154baa3b7a8b5a7b5b873b563b263b3727285b263b163b37275327285b263b3727532728575324210728572837563b26351636532613251322130 box12112_0_gram246_run0_eq (box12112_0_gram246_run32_eq)

def box12112_0_gram246 : Tree 12 := .close 47 0xb1a4b432b132a132a341431043b2b372a1724031a7b5a3b5a285b563b26343b2b372425154baa3b7a8b5a7b5b873b563b263b3727285b263b163b37275327285b263b3727532728575324210728572837563b26351636532613251322130
private theorem box12112_0_gram246_checked : box12112_0_gram246.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram245_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram246_run (by decide +kernel)

private def box12112_0_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram245_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b1327132a251a721b321b1a57285b563b263b372a17275327132a251728575637632a19472839183b2639362b16281326132513292712130))).map Grid.toRows)
private def box12112_0_gram247_run0 : Option (Grid 12) := box12112_0_gram247_run0Rows.map Grid.ofRows
private theorem box12112_0_gram247_run0_eq : (box12112_0_gram245_right.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5b563b372a172b1327132a251a721b321b1a57285b563b263b372a17275327132a251728575637632a19472839183b2639362b16281326132513292712130)) = box12112_0_gram247_run0 := by decide +kernel

private def box12112_0_gram247_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram247_run0.bind (run row12112Orientation.signs 2 0x51baa1b7))).map Grid.toRows)
private def box12112_0_gram247_run32 : Option (Grid 12) := box12112_0_gram247_run32Rows.map Grid.ofRows
private theorem box12112_0_gram247_run32_eq : (box12112_0_gram247_run0.bind (run row12112Orientation.signs 2 0x51baa1b7)) = box12112_0_gram247_run32 := by decide +kernel

private theorem box12112_0_gram247_run : box12112_0_gram245_right.bind (run row12112Orientation.signs 34 0x51baa1b7b1a5b563b372a172b1327132a251a721b321b1a57285b563b263b372a17275327132a251728575637632a19472839183b2639362b16281326132513292712130) = box12112_0_gram247_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x51baa1b7b1a5b563b372a172b1327132a251a721b321b1a57285b563b263b372a17275327132a251728575637632a19472839183b2639362b16281326132513292712130 box12112_0_gram247_run0_eq (box12112_0_gram247_run32_eq)

def box12112_0_gram247 : Tree 12 := .close 34 0x51baa1b7b1a5b563b372a172b1327132a251a721b321b1a57285b563b263b372a17275327132a251728575637632a19472839183b2639362b16281326132513292712130
private theorem box12112_0_gram247_checked : box12112_0_gram247.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram245_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram247_run (by decide +kernel)

def box12112_0_gram245 : Tree 12 := .split 3 0x728575637683 2 3 (29519347427611) box12112_0_gram246 box12112_0_gram247
private theorem box12112_0_gram245_checked : box12112_0_gram245.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram243_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram245_run box12112_0_gram245_left_eq box12112_0_gram245_right_eq box12112_0_gram246_checked box12112_0_gram247_checked

def box12112_0_gram243 : Tree 12 := .split 6 0x516386535162653261326032 2 8 (-180177260714722) box12112_0_gram244 box12112_0_gram245
private theorem box12112_0_gram243_checked : box12112_0_gram243.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram242_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram243_run box12112_0_gram243_left_eq box12112_0_gram243_right_eq box12112_0_gram244_checked box12112_0_gram245_checked

private def box12112_0_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram242_right.bind (run row12112Orientation.signs 3 0x756376836532))).map Grid.toRows)
private def box12112_0_gram248_run0 : Option (Grid 12) := box12112_0_gram248_run0Rows.map Grid.ofRows
private theorem box12112_0_gram248_run0_eq : (box12112_0_gram242_right.bind (run row12112Orientation.signs 3 0x756376836532)) = box12112_0_gram248_run0 := by decide +kernel

private theorem box12112_0_gram248_run : box12112_0_gram242_right.bind (run row12112Orientation.signs 3 0x756376836532) = box12112_0_gram248_run0 :=
  box12112_0_gram248_run0_eq

private def box12112_0_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram248_run0 0 0 2 8 (-180177260714722) false).map Grid.toRows)
private def box12112_0_gram248_left : Option (Grid 12) := box12112_0_gram248_leftRows.map Grid.ofRows
private theorem box12112_0_gram248_left_eq : splitChild? row12112Orientation.signs box12112_0_gram248_run0 0 0 2 8 (-180177260714722) false = box12112_0_gram248_left := by decide +kernel

private def box12112_0_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram248_run0 0 0 2 8 (-180177260714722) true).map Grid.toRows)
private def box12112_0_gram248_right : Option (Grid 12) := box12112_0_gram248_rightRows.map Grid.ofRows
private theorem box12112_0_gram248_right_eq : splitChild? row12112Orientation.signs box12112_0_gram248_run0 0 0 2 8 (-180177260714722) true = box12112_0_gram248_right := by decide +kernel

private def box12112_0_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram248_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b37280628632753265326032328053867285b1657283b26351638653b3728062863275326532328053867285b5637563b2638653b3725162806261326032b387768372835082b8328632))).map Grid.toRows)
private def box12112_0_gram249_run0 : Option (Grid 12) := box12112_0_gram249_run0Rows.map Grid.ofRows
private theorem box12112_0_gram249_run0_eq : (box12112_0_gram248_left.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b37280628632753265326032328053867285b1657283b26351638653b3728062863275326532328053867285b5637563b2638653b3725162806261326032b387768372835082b8328632)) = box12112_0_gram249_run0 := by decide +kernel

private def box12112_0_gram249_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram249_run0.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b3728062863275326532))).map Grid.toRows)
private def box12112_0_gram249_run32 : Option (Grid 12) := box12112_0_gram249_run32Rows.map Grid.ofRows
private theorem box12112_0_gram249_run32_eq : (box12112_0_gram249_run0.bind (run row12112Orientation.signs 32 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b3728062863275326532)) = box12112_0_gram249_run32 := by decide +kernel

private def box12112_0_gram249_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram249_run32.bind (run row12112Orientation.signs 18 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b8327285))).map Grid.toRows)
private def box12112_0_gram249_run64 : Option (Grid 12) := box12112_0_gram249_run64Rows.map Grid.ofRows
private theorem box12112_0_gram249_run64_eq : (box12112_0_gram249_run32.bind (run row12112Orientation.signs 18 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b8327285)) = box12112_0_gram249_run64 := by decide +kernel

private theorem box12112_0_gram249_run : box12112_0_gram248_left.bind (run row12112Orientation.signs 82 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b37280628632753265326032328053867285b1657283b26351638653b3728062863275326532328053867285b5637563b2638653b3725162806261326032b387768372835082b8328632) = box12112_0_gram249_run64 :=
  run_from_eq row12112Orientation.signs 32 50 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b37280628632753265326032328053867285b1657283b26351638653b3728062863275326532328053867285b5637563b2638653b3725162806261326032b387768372835082b8328632 box12112_0_gram249_run0_eq (run_from_eq row12112Orientation.signs 32 18 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b3728062863275326532 box12112_0_gram249_run32_eq (box12112_0_gram249_run64_eq))

private def box12112_0_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram249_run64 0 0 2 3 (27657609674595) false).map Grid.toRows)
private def box12112_0_gram249_left : Option (Grid 12) := box12112_0_gram249_leftRows.map Grid.ofRows
private theorem box12112_0_gram249_left_eq : splitChild? row12112Orientation.signs box12112_0_gram249_run64 0 0 2 3 (27657609674595) false = box12112_0_gram249_left := by decide +kernel

private def box12112_0_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram249_run64 0 0 2 3 (27657609674595) true).map Grid.toRows)
private def box12112_0_gram249_right : Option (Grid 12) := box12112_0_gram249_rightRows.map Grid.ofRows
private theorem box12112_0_gram249_right_eq : splitChild? row12112Orientation.signs box12112_0_gram249_run64 0 0 2 3 (27657609674595) true = box12112_0_gram249_right := by decide +kernel

private def box12112_0_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram249_left.bind (run row12112Orientation.signs 32 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b5637563b263516376b2b37265324051a721512042105386a8b5a28572857283b5637563b2635063865376b25382b372a172b362b832863265327132613251322130))).map Grid.toRows)
private def box12112_0_gram250_run0 : Option (Grid 12) := box12112_0_gram250_run0Rows.map Grid.ofRows
private theorem box12112_0_gram250_run0_eq : (box12112_0_gram249_left.bind (run row12112Orientation.signs 32 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b5637563b263516376b2b37265324051a721512042105386a8b5a28572857283b5637563b2635063865376b25382b372a172b362b832863265327132613251322130)) = box12112_0_gram250_run0 := by decide +kernel

private def box12112_0_gram250_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram250_run0.bind (run row12112Orientation.signs 32 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b563))).map Grid.toRows)
private def box12112_0_gram250_run32 : Option (Grid 12) := box12112_0_gram250_run32Rows.map Grid.ofRows
private theorem box12112_0_gram250_run32_eq : (box12112_0_gram250_run0.bind (run row12112Orientation.signs 32 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b563)) = box12112_0_gram250_run32 := by decide +kernel

private def box12112_0_gram250_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram250_run32.bind (run row12112Orientation.signs 4 0x21ba21b7a2857285))).map Grid.toRows)
private def box12112_0_gram250_run64 : Option (Grid 12) := box12112_0_gram250_run64Rows.map Grid.ofRows
private theorem box12112_0_gram250_run64_eq : (box12112_0_gram250_run32.bind (run row12112Orientation.signs 4 0x21ba21b7a2857285)) = box12112_0_gram250_run64 := by decide +kernel

private theorem box12112_0_gram250_run : box12112_0_gram249_left.bind (run row12112Orientation.signs 68 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b5637563b263516376b2b37265324051a721512042105386a8b5a28572857283b5637563b2635063865376b25382b372a172b362b832863265327132613251322130) = box12112_0_gram250_run64 :=
  run_from_eq row12112Orientation.signs 32 36 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b5637563b263516376b2b37265324051a721512042105386a8b5a28572857283b5637563b2635063865376b25382b372a172b362b832863265327132613251322130 box12112_0_gram250_run0_eq (run_from_eq row12112Orientation.signs 32 4 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b563 box12112_0_gram250_run32_eq (box12112_0_gram250_run64_eq))

def box12112_0_gram250 : Tree 12 := .close 68 0x21ba21b7a2857285b1a482b3a1b2b372a852b432b132a1327132a2b142b14251431054ba7285b1a482b3b263a3b2b372a172b432b132425140514310a3b7a7b5a2857285a365b5637563b263516376b2b37265324051a721512042105386a8b5a28572857283b5637563b2635063865376b25382b372a172b362b832863265327132613251322130
private theorem box12112_0_gram250_checked : box12112_0_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram249_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram250_run (by decide +kernel)

private def box12112_0_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram249_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_0_gram251_run0 : Option (Grid 12) := box12112_0_gram251_run0Rows.map Grid.ofRows
private theorem box12112_0_gram251_run0_eq : (box12112_0_gram249_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_0_gram251_run0 := by decide +kernel

private theorem box12112_0_gram251_run : box12112_0_gram249_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_0_gram251_run0 :=
  box12112_0_gram251_run0_eq

def box12112_0_gram251 : Tree 12 := .close 1 0x8032
private theorem box12112_0_gram251_checked : box12112_0_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram249_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram251_run (by decide +kernel)

def box12112_0_gram249 : Tree 12 := .split 82 0xa8b5a2857285b5637563b26376b2b372b832a8b57285b5637563b26376b2b372b832728572837563b263a7b276b2b3726532328054ba538672857283b5637563b263865376b2b3728062863265323280538672857283b2638653b37280628632753265326032328053867285b1657283b26351638653b3728062863275326532328053867285b5637563b2638653b3725162806261326032b387768372835082b8328632 2 3 (27657609674595) box12112_0_gram250 box12112_0_gram251
private theorem box12112_0_gram249_checked : box12112_0_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram248_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram249_run box12112_0_gram249_left_eq box12112_0_gram249_right_eq box12112_0_gram250_checked box12112_0_gram251_checked

private def box12112_0_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram248_right.bind (run row12112Orientation.signs 22 0x51b2b132b563b263b3727285b263b37275327285b263b372b173b263b37275327285b263b37275327285b263))).map Grid.toRows)
private def box12112_0_gram252_run0 : Option (Grid 12) := box12112_0_gram252_run0Rows.map Grid.ofRows
private theorem box12112_0_gram252_run0_eq : (box12112_0_gram248_right.bind (run row12112Orientation.signs 22 0x51b2b132b563b263b3727285b263b37275327285b263b372b173b263b37275327285b263b37275327285b263)) = box12112_0_gram252_run0 := by decide +kernel

private theorem box12112_0_gram252_run : box12112_0_gram248_right.bind (run row12112Orientation.signs 22 0x51b2b132b563b263b3727285b263b37275327285b263b372b173b263b37275327285b263b37275327285b263) = box12112_0_gram252_run0 :=
  box12112_0_gram252_run0_eq

private def box12112_0_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram252_run0 0 0 2 3 (29519347427611) false).map Grid.toRows)
private def box12112_0_gram252_left : Option (Grid 12) := box12112_0_gram252_leftRows.map Grid.ofRows
private theorem box12112_0_gram252_left_eq : splitChild? row12112Orientation.signs box12112_0_gram252_run0 0 0 2 3 (29519347427611) false = box12112_0_gram252_left := by decide +kernel

private def box12112_0_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_0_gram252_run0 0 0 2 3 (29519347427611) true).map Grid.toRows)
private def box12112_0_gram252_right : Option (Grid 12) := box12112_0_gram252_rightRows.map Grid.ofRows
private theorem box12112_0_gram252_right_eq : splitChild? row12112Orientation.signs box12112_0_gram252_run0 0 0 2 3 (29519347427611) true = box12112_0_gram252_right := by decide +kernel

private def box12112_0_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram252_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532a2b8a8b57285b873b5637563b26376b2b372a3b67285b263a6b2b372b36275327285b263b372753251327285a3657283b2635163b372b3627532653261322130))).map Grid.toRows)
private def box12112_0_gram253_run0 : Option (Grid 12) := box12112_0_gram253_run0Rows.map Grid.ofRows
private theorem box12112_0_gram253_run0_eq : (box12112_0_gram252_left.bind (run row12112Orientation.signs 32 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532a2b8a8b57285b873b5637563b26376b2b372a3b67285b263a6b2b372b36275327285b263b372753251327285a3657283b2635163b372b3627532653261322130)) = box12112_0_gram253_run0 := by decide +kernel

private def box12112_0_gram253_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram253_run0.bind (run row12112Orientation.signs 30 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532))).map Grid.toRows)
private def box12112_0_gram253_run32 : Option (Grid 12) := box12112_0_gram253_run32Rows.map Grid.ofRows
private theorem box12112_0_gram253_run32_eq : (box12112_0_gram253_run0.bind (run row12112Orientation.signs 30 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532)) = box12112_0_gram253_run32 := by decide +kernel

private theorem box12112_0_gram253_run : box12112_0_gram252_left.bind (run row12112Orientation.signs 62 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532a2b8a8b57285b873b5637563b26376b2b372a3b67285b263a6b2b372b36275327285b263b372753251327285a3657283b2635163b372b3627532653261322130) = box12112_0_gram253_run32 :=
  run_from_eq row12112Orientation.signs 32 30 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532a2b8a8b57285b873b5637563b26376b2b372a3b67285b263a6b2b372b36275327285b263b372753251327285a3657283b2635163b372b3627532653261322130 box12112_0_gram253_run0_eq (box12112_0_gram253_run32_eq)

def box12112_0_gram253 : Tree 12 := .close 62 0x21a3a253a352a132a341a231a3b243b2b372a172425154baa2b842a5a285b263a7b2b432425154baa2b8a8b5a7b5b8a542a5a285b873b372b362b532a2b8a8b57285b873b5637563b26376b2b372a3b67285b263a6b2b372b36275327285b263b372753251327285a3657283b2635163b372b3627532653261322130
private theorem box12112_0_gram253_checked : box12112_0_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram252_left = true :=
  Tree.checkToFrom_close_eq box12112_0_gram253_run (by decide +kernel)

private def box12112_0_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram252_right.bind (run row12112Orientation.signs 30 0x21b7b1a57285a194b563b263b3729172a15275327132a2b1b321b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130))).map Grid.toRows)
private def box12112_0_gram254_run0 : Option (Grid 12) := box12112_0_gram254_run0Rows.map Grid.ofRows
private theorem box12112_0_gram254_run0_eq : (box12112_0_gram252_right.bind (run row12112Orientation.signs 30 0x21b7b1a57285a194b563b263b3729172a15275327132a2b1b321b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130)) = box12112_0_gram254_run0 := by decide +kernel

private theorem box12112_0_gram254_run : box12112_0_gram252_right.bind (run row12112Orientation.signs 30 0x21b7b1a57285a194b563b263b3729172a15275327132a2b1b321b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130) = box12112_0_gram254_run0 :=
  box12112_0_gram254_run0_eq

def box12112_0_gram254 : Tree 12 := .close 30 0x21b7b1a57285a194b563b263b3729172a15275327132a2b1b321b1a5a2857285a19472839183b563b263b372936275326532b1328132513292712130
private theorem box12112_0_gram254_checked : box12112_0_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram252_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram254_run (by decide +kernel)

def box12112_0_gram252 : Tree 12 := .split 22 0x51b2b132b563b263b3727285b263b37275327285b263b372b173b263b37275327285b263b37275327285b263 2 3 (29519347427611) box12112_0_gram253 box12112_0_gram254
private theorem box12112_0_gram252_checked : box12112_0_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram248_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram252_run box12112_0_gram252_left_eq box12112_0_gram252_right_eq box12112_0_gram253_checked box12112_0_gram254_checked

def box12112_0_gram248 : Tree 12 := .split 3 0x756376836532 2 8 (-180177260714722) box12112_0_gram249 box12112_0_gram252
private theorem box12112_0_gram248_checked : box12112_0_gram248.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram242_right = true :=
  Tree.checkToFrom_split_eq box12112_0_gram248_run box12112_0_gram248_left_eq box12112_0_gram248_right_eq box12112_0_gram249_checked box12112_0_gram252_checked

def box12112_0_gram242 : Tree 12 := .split 2 0x72832130 3 6 (33778390474814) box12112_0_gram243 box12112_0_gram248
private theorem box12112_0_gram242_checked : box12112_0_gram242.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram241_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram242_run box12112_0_gram242_left_eq box12112_0_gram242_right_eq box12112_0_gram243_checked box12112_0_gram248_checked

private def box12112_0_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram241_right.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387a285728591837183b873b263b3729362815280528132513250329271823175215120a19472839183b26350639362653281326132513260329271823172302130))).map Grid.toRows)
private def box12112_0_gram255_run0 : Option (Grid 12) := box12112_0_gram255_run0Rows.map Grid.ofRows
private theorem box12112_0_gram255_run0_eq : (box12112_0_gram241_right.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387a285728591837183b873b263b3729362815280528132513250329271823175215120a19472839183b26350639362653281326132513260329271823172302130)) = box12112_0_gram255_run0 := by decide +kernel

private def box12112_0_gram255_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram255_run0.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387))).map Grid.toRows)
private def box12112_0_gram255_run32 : Option (Grid 12) := box12112_0_gram255_run32Rows.map Grid.ofRows
private theorem box12112_0_gram255_run32_eq : (box12112_0_gram255_run0.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387)) = box12112_0_gram255_run32 := by decide +kernel

private def box12112_0_gram255_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram255_run32.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071))).map Grid.toRows)
private def box12112_0_gram255_run64 : Option (Grid 12) := box12112_0_gram255_run64Rows.map Grid.ofRows
private theorem box12112_0_gram255_run64_eq : (box12112_0_gram255_run32.bind (run row12112Orientation.signs 32 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071)) = box12112_0_gram255_run64 := by decide +kernel

private def box12112_0_gram255_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_0_gram255_run64.bind (run row12112Orientation.signs 15 0x819691a461a49183a65365829382a372a17293628231a721a32186906480))).map Grid.toRows)
private def box12112_0_gram255_run96 : Option (Grid 12) := box12112_0_gram255_run96Rows.map Grid.ofRows
private theorem box12112_0_gram255_run96_eq : (box12112_0_gram255_run64.bind (run row12112Orientation.signs 15 0x819691a461a49183a65365829382a372a17293628231a721a32186906480)) = box12112_0_gram255_run96 := by decide +kernel

private theorem box12112_0_gram255_run : box12112_0_gram241_right.bind (run row12112Orientation.signs 111 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387a285728591837183b873b263b3729362815280528132513250329271823175215120a19472839183b26350639362653281326132513260329271823172302130) = box12112_0_gram255_run96 :=
  run_from_eq row12112Orientation.signs 32 79 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387a285728591837183b873b263b3729362815280528132513250329271823175215120a19472839183b26350639362653281326132513260329271823172302130 box12112_0_gram255_run0_eq (run_from_eq row12112Orientation.signs 32 47 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387 box12112_0_gram255_run32_eq (run_from_eq row12112Orientation.signs 32 15 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071 box12112_0_gram255_run64_eq (box12112_0_gram255_run96_eq)))

def box12112_0_gram255 : Tree 12 := .close 111 0x819691a461a49183a65365829382a372a17293628231a721a3218690648081306098a6b7928690867285a19476839183a2536082a172936290628062a251a9414031a7217521a32186906098a3b7b3878692b372a1729062a37192719071a251a72160989065a1949183b873b26386929582508270328491439192719071a9418231a2857285b372a172936286327632813270329271823190317521b387a285728591837183b873b263b3729362815280528132513250329271823175215120a19472839183b26350639362653281326132513260329271823172302130
private theorem box12112_0_gram255_checked : box12112_0_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram241_right = true :=
  Tree.checkToFrom_close_eq box12112_0_gram255_run (by decide +kernel)

def box12112_0_gram241 : Tree 12 := .split 2 0x86527280 2 3 (45428816781313) box12112_0_gram242 box12112_0_gram255
theorem box12112_0_gram241_checked : box12112_0_gram241.checkToFrom row12112Orientation.signs (fun _ => false) box12112_0_gram240_left = true :=
  Tree.checkToFrom_split_eq box12112_0_gram241_run box12112_0_gram241_left_eq box12112_0_gram241_right_eq box12112_0_gram242_checked box12112_0_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
