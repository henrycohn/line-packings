module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram859_left.bind (run row12112Orientation.signs 1 0xb263))).map Grid.toRows)
private def box12112_29_gram860_run0 : Option (Grid 12) := box12112_29_gram860_run0Rows.map Grid.ofRows
private theorem box12112_29_gram860_run0_eq : (box12112_29_gram859_left.bind (run row12112Orientation.signs 1 0xb263)) = box12112_29_gram860_run0 := by decide +kernel

private theorem box12112_29_gram860_run : box12112_29_gram859_left.bind (run row12112Orientation.signs 1 0xb263) = box12112_29_gram860_run0 :=
  box12112_29_gram860_run0_eq

private def box12112_29_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram860_run0 0 0 3 6 (91862013179071) false).map Grid.toRows)
private def box12112_29_gram860_left : Option (Grid 12) := box12112_29_gram860_leftRows.map Grid.ofRows
private theorem box12112_29_gram860_left_eq : splitChild? row12112Orientation.signs box12112_29_gram860_run0 0 0 3 6 (91862013179071) false = box12112_29_gram860_left := by decide +kernel

private def box12112_29_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram860_run0 0 0 3 6 (91862013179071) true).map Grid.toRows)
private def box12112_29_gram860_right : Option (Grid 12) := box12112_29_gram860_rightRows.map Grid.ofRows
private theorem box12112_29_gram860_right_eq : splitChild? row12112Orientation.signs box12112_29_gram860_run0 0 0 3 6 (91862013179071) true = box12112_29_gram860_right := by decide +kernel

private def box12112_29_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram860_left.bind (run row12112Orientation.signs 5 0xb1737563726376836532))).map Grid.toRows)
private def box12112_29_gram861_run0 : Option (Grid 12) := box12112_29_gram861_run0Rows.map Grid.ofRows
private theorem box12112_29_gram861_run0_eq : (box12112_29_gram860_left.bind (run row12112Orientation.signs 5 0xb1737563726376836532)) = box12112_29_gram861_run0 := by decide +kernel

private theorem box12112_29_gram861_run : box12112_29_gram860_left.bind (run row12112Orientation.signs 5 0xb1737563726376836532) = box12112_29_gram861_run0 :=
  box12112_29_gram861_run0_eq

private def box12112_29_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram861_run0 0 0 2 8 (-141828560338007) false).map Grid.toRows)
private def box12112_29_gram861_left : Option (Grid 12) := box12112_29_gram861_leftRows.map Grid.ofRows
private theorem box12112_29_gram861_left_eq : splitChild? row12112Orientation.signs box12112_29_gram861_run0 0 0 2 8 (-141828560338007) false = box12112_29_gram861_left := by decide +kernel

private def box12112_29_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram861_run0 0 0 2 8 (-141828560338007) true).map Grid.toRows)
private def box12112_29_gram861_right : Option (Grid 12) := box12112_29_gram861_rightRows.map Grid.ofRows
private theorem box12112_29_gram861_right_eq : splitChild? row12112Orientation.signs box12112_29_gram861_run0 0 0 2 8 (-141828560338007) true = box12112_29_gram861_right := by decide +kernel

private def box12112_29_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram861_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372a2857285b263))).map Grid.toRows)
private def box12112_29_gram862_run0 : Option (Grid 12) := box12112_29_gram862_run0Rows.map Grid.ofRows
private theorem box12112_29_gram862_run0_eq : (box12112_29_gram861_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372a2857285b263)) = box12112_29_gram862_run0 := by decide +kernel

private theorem box12112_29_gram862_run : box12112_29_gram861_left.bind (run row12112Orientation.signs 7 0xb263b372b263b372a2857285b263) = box12112_29_gram862_run0 :=
  box12112_29_gram862_run0_eq

private def box12112_29_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram862_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram862_left : Option (Grid 12) := box12112_29_gram862_leftRows.map Grid.ofRows
private theorem box12112_29_gram862_left_eq : splitChild? row12112Orientation.signs box12112_29_gram862_run0 0 0 2 3 (41425312911852) false = box12112_29_gram862_left := by decide +kernel

private def box12112_29_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram862_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram862_right : Option (Grid 12) := box12112_29_gram862_rightRows.map Grid.ofRows
private theorem box12112_29_gram862_right_eq : splitChild? row12112Orientation.signs box12112_29_gram862_run0 0 0 2 3 (41425312911852) true = box12112_29_gram862_right := by decide +kernel

private def box12112_29_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram862_left.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b5728572b3b873b563b263b372b3627532728572837563b2635163b372b3625162653261322130))).map Grid.toRows)
private def box12112_29_gram863_run0 : Option (Grid 12) := box12112_29_gram863_run0Rows.map Grid.ofRows
private theorem box12112_29_gram863_run0_eq : (box12112_29_gram862_left.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b5728572b3b873b563b263b372b3627532728572837563b2635163b372b3625162653261322130)) = box12112_29_gram863_run0 := by decide +kernel

private def box12112_29_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram863_run0.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263))).map Grid.toRows)
private def box12112_29_gram863_run32 : Option (Grid 12) := box12112_29_gram863_run32Rows.map Grid.ofRows
private theorem box12112_29_gram863_run32_eq : (box12112_29_gram863_run0.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263)) = box12112_29_gram863_run32 := by decide +kernel

private def box12112_29_gram863_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram863_run32.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285))).map Grid.toRows)
private def box12112_29_gram863_run64 : Option (Grid 12) := box12112_29_gram863_run64Rows.map Grid.ofRows
private theorem box12112_29_gram863_run64_eq : (box12112_29_gram863_run32.bind (run row12112Orientation.signs 32 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285)) = box12112_29_gram863_run64 := by decide +kernel

private def box12112_29_gram863_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram863_run64.bind (run row12112Orientation.signs 13 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532))).map Grid.toRows)
private def box12112_29_gram863_run96 : Option (Grid 12) := box12112_29_gram863_run96Rows.map Grid.ofRows
private theorem box12112_29_gram863_run96_eq : (box12112_29_gram863_run64.bind (run row12112Orientation.signs 13 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532)) = box12112_29_gram863_run96 := by decide +kernel

private theorem box12112_29_gram863_run : box12112_29_gram862_left.bind (run row12112Orientation.signs 109 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b5728572b3b873b563b263b372b3627532728572837563b2635163b372b3625162653261322130) = box12112_29_gram863_run96 :=
  run_from_eq row12112Orientation.signs 32 77 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b5728572b3b873b563b263b372b3627532728572837563b2635163b372b3625162653261322130 box12112_29_gram863_run0_eq (run_from_eq row12112Orientation.signs 32 45 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263 box12112_29_gram863_run32_eq (run_from_eq row12112Orientation.signs 32 13 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285 box12112_29_gram863_run64_eq (box12112_29_gram863_run96_eq)))

def box12112_29_gram863 : Tree 12 := .close 109 0x5431432151ba43b2a152b132425154ba51ba42a52153b372b532b4324251532154ba51bab532b132a1325132a32153b8a2b842a57285a865b8738673b263a25376b2b372b362a352b53275326532a132a6b8a3b853b8a2b87285a86572b3a6b8a8b5b8738673b26376b2b372b362a6327632b53275326532a3b853b8a2b8a8b5728572b3b873b263b372b362b532753253b8728572b3b873b263b372b362b5327532a3b7728572b3b263b372b3627532a7b8a8b5728572b3b873b563b263b372b3627532728572837563b2635163b372b3625162653261322130
private theorem box12112_29_gram863_checked : box12112_29_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram862_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram863_run (by decide +kernel)

private def box12112_29_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram862_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728575325132728572837563b263b3725162653261322130))).map Grid.toRows)
private def box12112_29_gram864_run0 : Option (Grid 12) := box12112_29_gram864_run0Rows.map Grid.ofRows
private theorem box12112_29_gram864_run0_eq : (box12112_29_gram862_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728575325132728572837563b263b3725162653261322130)) = box12112_29_gram864_run0 := by decide +kernel

private theorem box12112_29_gram864_run : box12112_29_gram862_right.bind (run row12112Orientation.signs 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728575325132728572837563b263b3725162653261322130) = box12112_29_gram864_run0 :=
  box12112_29_gram864_run0_eq

private def box12112_29_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram864_run0 0 0 3 6 (80115272322727) false).map Grid.toRows)
private def box12112_29_gram864_left : Option (Grid 12) := box12112_29_gram864_leftRows.map Grid.ofRows
private theorem box12112_29_gram864_left_eq : splitChild? row12112Orientation.signs box12112_29_gram864_run0 0 0 3 6 (80115272322727) false = box12112_29_gram864_left := by decide +kernel

private def box12112_29_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram864_run0 0 0 3 6 (80115272322727) true).map Grid.toRows)
private def box12112_29_gram864_right : Option (Grid 12) := box12112_29_gram864_rightRows.map Grid.ofRows
private theorem box12112_29_gram864_right_eq : splitChild? row12112Orientation.signs box12112_29_gram864_run0 0 0 3 6 (80115272322727) true = box12112_29_gram864_right := by decide +kernel

private def box12112_29_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram864_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b3627285a0857563b263b06376b2b372b362a8b5b8738673b563b26350627632653261326032))).map Grid.toRows)
private def box12112_29_gram865_run0 : Option (Grid 12) := box12112_29_gram865_run0Rows.map Grid.ofRows
private theorem box12112_29_gram865_run0_eq : (box12112_29_gram864_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b3627285a0857563b263b06376b2b372b362a8b5b8738673b563b26350627632653261326032)) = box12112_29_gram865_run0 := by decide +kernel

private theorem box12112_29_gram865_run : box12112_29_gram864_left.bind (run row12112Orientation.signs 24 0xb263b372b362b263b372b3627285a0857563b263b06376b2b372b362a8b5b8738673b563b26350627632653261326032) = box12112_29_gram865_run0 :=
  box12112_29_gram865_run0_eq

private def box12112_29_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram865_run0 0 0 2 8 (-153078703905424) false).map Grid.toRows)
private def box12112_29_gram865_left : Option (Grid 12) := box12112_29_gram865_leftRows.map Grid.ofRows
private theorem box12112_29_gram865_left_eq : splitChild? row12112Orientation.signs box12112_29_gram865_run0 0 0 2 8 (-153078703905424) false = box12112_29_gram865_left := by decide +kernel

private def box12112_29_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram865_run0 0 0 2 8 (-153078703905424) true).map Grid.toRows)
private def box12112_29_gram865_right : Option (Grid 12) := box12112_29_gram865_rightRows.map Grid.ofRows
private theorem box12112_29_gram865_right_eq : splitChild? row12112Orientation.signs box12112_29_gram865_run0 0 0 2 8 (-153078703905424) true = box12112_29_gram865_right := by decide +kernel

private def box12112_29_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram865_left.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2b872b37291727632653271325032a721a1505120a2b8a0b89286a8b5a28572857583728371838673b56350635382b082508280628152b832863276328132b032))).map Grid.toRows)
private def box12112_29_gram866_run0 : Option (Grid 12) := box12112_29_gram866_run0Rows.map Grid.ofRows
private theorem box12112_29_gram866_run0_eq : (box12112_29_gram865_left.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2b872b37291727632653271325032a721a1505120a2b8a0b89286a8b5a28572857583728371838673b56350635382b082508280628152b832863276328132b032)) = box12112_29_gram866_run0 := by decide +kernel

private def box12112_29_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram866_run0.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2))).map Grid.toRows)
private def box12112_29_gram866_run32 : Option (Grid 12) := box12112_29_gram866_run32Rows.map Grid.ofRows
private theorem box12112_29_gram866_run32_eq : (box12112_29_gram866_run0.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2)) = box12112_29_gram866_run32 := by decide +kernel

private def box12112_29_gram866_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram866_run32.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321))).map Grid.toRows)
private def box12112_29_gram866_run64 : Option (Grid 12) := box12112_29_gram866_run64Rows.map Grid.ofRows
private theorem box12112_29_gram866_run64_eq : (box12112_29_gram866_run32.bind (run row12112Orientation.signs 32 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321)) = box12112_29_gram866_run64 := by decide +kernel

private def box12112_29_gram866_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram866_run64.bind (run row12112Orientation.signs 21 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5))).map Grid.toRows)
private def box12112_29_gram866_run96 : Option (Grid 12) := box12112_29_gram866_run96Rows.map Grid.ofRows
private theorem box12112_29_gram866_run96_eq : (box12112_29_gram866_run64.bind (run row12112Orientation.signs 21 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5)) = box12112_29_gram866_run96 := by decide +kernel

private theorem box12112_29_gram866_run : box12112_29_gram865_left.bind (run row12112Orientation.signs 117 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2b872b37291727632653271325032a721a1505120a2b8a0b89286a8b5a28572857583728371838673b56350635382b082508280628152b832863276328132b032) = box12112_29_gram866_run96 :=
  run_from_eq row12112Orientation.signs 32 85 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2b872b37291727632653271325032a721a1505120a2b8a0b89286a8b5a28572857583728371838673b56350635382b082508280628152b832863276328132b032 box12112_29_gram866_run0_eq (run_from_eq row12112Orientation.signs 32 53 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2 box12112_29_gram866_run32_eq (run_from_eq row12112Orientation.signs 32 21 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321 box12112_29_gram866_run64_eq (box12112_29_gram866_run96_eq)))

def box12112_29_gram866 : Tree 12 := .close 117 0xa4b3b483b8738473845374b2a3b243b2b372b342b43242b142a142513251a3215321432151ba549642a5b1a57285a165a6b3a2b3b5a3b563a2536532b1329571645142517521a321532151baa3b8a865a16591a4a194a6b3b5a3b263a253b3729172b362b132a132a321a3b57285a194b5637563b263a25376b2b872b3729172b362a1327132a321a150a3b8a2b8a0b8a3b75496a3869286a8b57285a1948673b5637563b263a6b276b2b872b37291727632653271325032a721a1505120a2b8a0b89286a8b5a28572857583728371838673b56350635382b082508280628152b832863276328132b032
private theorem box12112_29_gram866_checked : box12112_29_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram865_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram866_run (by decide +kernel)

private def box12112_29_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram865_right.bind (run row12112Orientation.signs 32 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362a152a6327632b1327132b032a321a3b8a2b842989286a8b5a3b572b3b8738673b563b263b372b362a152a3b8a2b8a3b6a8b5b873b563b263a6b2b37276327285))).map Grid.toRows)
private def box12112_29_gram867_run0 : Option (Grid 12) := box12112_29_gram867_run0Rows.map Grid.ofRows
private theorem box12112_29_gram867_run0_eq : (box12112_29_gram865_right.bind (run row12112Orientation.signs 32 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362a152a6327632b1327132b032a321a3b8a2b842989286a8b5a3b572b3b8738673b563b263b372b362a152a3b8a2b8a3b6a8b5b873b563b263a6b2b37276327285)) = box12112_29_gram867_run0 := by decide +kernel

private def box12112_29_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram867_run0.bind (run row12112Orientation.signs 32 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362))).map Grid.toRows)
private def box12112_29_gram867_run32 : Option (Grid 12) := box12112_29_gram867_run32Rows.map Grid.ofRows
private theorem box12112_29_gram867_run32_eq : (box12112_29_gram867_run0.bind (run row12112Orientation.signs 32 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362)) = box12112_29_gram867_run32 := by decide +kernel

private def box12112_29_gram867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram867_run32.bind (run row12112Orientation.signs 12 0xb194b432432142a54391a2b893b6a86591a4a15265325321))).map Grid.toRows)
private def box12112_29_gram867_run64 : Option (Grid 12) := box12112_29_gram867_run64Rows.map Grid.ofRows
private theorem box12112_29_gram867_run64_eq : (box12112_29_gram867_run32.bind (run row12112Orientation.signs 12 0xb194b432432142a54391a2b893b6a86591a4a15265325321)) = box12112_29_gram867_run64 := by decide +kernel

private theorem box12112_29_gram867_run : box12112_29_gram865_right.bind (run row12112Orientation.signs 76 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362a152a6327632b1327132b032a321a3b8a2b842989286a8b5a3b572b3b8738673b563b263b372b362a152a3b8a2b8a3b6a8b5b873b563b263a6b2b37276327285) = box12112_29_gram867_run64 :=
  run_from_eq row12112Orientation.signs 32 44 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362a152a6327632b1327132b032a321a3b8a2b842989286a8b5a3b572b3b8738673b563b263b372b362a152a3b8a2b8a3b6a8b5b873b563b263a6b2b37276327285 box12112_29_gram867_run0_eq (run_from_eq row12112Orientation.signs 32 12 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362 box12112_29_gram867_run32_eq (box12112_29_gram867_run64_eq))

def box12112_29_gram867 : Tree 12 := .close 76 0xb194b432432142a54391a2b893b6a86591a4a15265325321b98051baa6b8a2b8a865b873a152b5326532532151baa6b8a2b8a865b3729172b362936290628062a15251baa6b8a8b5a6b372b3b8738673b563b263b372b362a152a6327632b1327132b032a321a3b8a2b842989286a8b5a3b572b3b8738673b563b263b372b362a152a3b8a2b8a3b6a8b5b873b563b263a6b2b37276327285
private theorem box12112_29_gram867_checked : box12112_29_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram867_run (by decide +kernel)

def box12112_29_gram865 : Tree 12 := .split 24 0xb263b372b362b263b372b3627285a0857563b263b06376b2b372b362a8b5b8738673b563b26350627632653261326032 2 8 (-153078703905424) box12112_29_gram866 box12112_29_gram867
private theorem box12112_29_gram865_checked : box12112_29_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram864_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram865_run box12112_29_gram865_left_eq box12112_29_gram865_right_eq box12112_29_gram866_checked box12112_29_gram867_checked

private def box12112_29_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram864_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563b263b06376b2b3729172b3629062a15276326532b1327132513253b8a2b89286a8b5728572b3b8738673b5637563b26376b2b372b362b0627632653261326032))).map Grid.toRows)
private def box12112_29_gram868_run0 : Option (Grid 12) := box12112_29_gram868_run0Rows.map Grid.ofRows
private theorem box12112_29_gram868_run0_eq : (box12112_29_gram864_right.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563b263b06376b2b3729172b3629062a15276326532b1327132513253b8a2b89286a8b5728572b3b8738673b5637563b26376b2b372b362b0627632653261326032)) = box12112_29_gram868_run0 := by decide +kernel

private def box12112_29_gram868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram868_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563))).map Grid.toRows)
private def box12112_29_gram868_run32 : Option (Grid 12) := box12112_29_gram868_run32Rows.map Grid.ofRows
private theorem box12112_29_gram868_run32_eq : (box12112_29_gram868_run0.bind (run row12112Orientation.signs 32 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563)) = box12112_29_gram868_run32 := by decide +kernel

private def box12112_29_gram868_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram868_run32.bind (run row12112Orientation.signs 10 0xb1a4a154b432b1324391425151ba93b654969586))).map Grid.toRows)
private def box12112_29_gram868_run64 : Option (Grid 12) := box12112_29_gram868_run64Rows.map Grid.ofRows
private theorem box12112_29_gram868_run64_eq : (box12112_29_gram868_run32.bind (run row12112Orientation.signs 10 0xb1a4a154b432b1324391425151ba93b654969586)) = box12112_29_gram868_run64 := by decide +kernel

private theorem box12112_29_gram868_run : box12112_29_gram864_right.bind (run row12112Orientation.signs 74 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563b263b06376b2b3729172b3629062a15276326532b1327132513253b8a2b89286a8b5728572b3b8738673b5637563b26376b2b372b362b0627632653261326032) = box12112_29_gram868_run64 :=
  run_from_eq row12112Orientation.signs 32 42 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563b263b06376b2b3729172b3629062a15276326532b1327132513253b8a2b89286a8b5728572b3b8738673b5637563b26376b2b372b362b0627632653261326032 box12112_29_gram868_run0_eq (run_from_eq row12112Orientation.signs 32 10 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563 box12112_29_gram868_run32_eq (box12112_29_gram868_run64_eq))

def box12112_29_gram868 : Tree 12 := .close 74 0xb1a4a154b432b1324391425151ba93b65496958642a591a4a1948673b26376b2b3729172b362a1527632b5326532b13271326451b98051ba53b8a2b8549695869286a8b57285a19472b380b3b8738673b5637563b263b06376b2b3729172b3629062a15276326532b1327132513253b8a2b89286a8b5728572b3b8738673b5637563b26376b2b372b362b0627632653261326032
private theorem box12112_29_gram868_checked : box12112_29_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram864_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram868_run (by decide +kernel)

def box12112_29_gram864 : Tree 12 := .split 26 0xb263b372b362b263b372b362b263b372b362b263b372b362b263b372728575325132728572837563b263b3725162653261322130 3 6 (80115272322727) box12112_29_gram865 box12112_29_gram868
private theorem box12112_29_gram864_checked : box12112_29_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram862_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram864_run box12112_29_gram864_left_eq box12112_29_gram864_right_eq box12112_29_gram865_checked box12112_29_gram868_checked

def box12112_29_gram862 : Tree 12 := .split 7 0xb263b372b263b372a2857285b263 2 3 (41425312911852) box12112_29_gram863 box12112_29_gram864
private theorem box12112_29_gram862_checked : box12112_29_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram861_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram862_run box12112_29_gram862_left_eq box12112_29_gram862_right_eq box12112_29_gram863_checked box12112_29_gram864_checked

private def box12112_29_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram861_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b3727283b263b3727285b263))).map Grid.toRows)
private def box12112_29_gram869_run0 : Option (Grid 12) := box12112_29_gram869_run0Rows.map Grid.ofRows
private theorem box12112_29_gram869_run0_eq : (box12112_29_gram861_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b3727283b263b3727285b263)) = box12112_29_gram869_run0 := by decide +kernel

private theorem box12112_29_gram869_run : box12112_29_gram861_right.bind (run row12112Orientation.signs 13 0xb263b372b362b263b372b362b263b3727283b263b3727285b263) = box12112_29_gram869_run0 :=
  box12112_29_gram869_run0_eq

private def box12112_29_gram869_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram869_run0 0 0 2 3 (41425312911852) false).map Grid.toRows)
private def box12112_29_gram869_left : Option (Grid 12) := box12112_29_gram869_leftRows.map Grid.ofRows
private theorem box12112_29_gram869_left_eq : splitChild? row12112Orientation.signs box12112_29_gram869_run0 0 0 2 3 (41425312911852) false = box12112_29_gram869_left := by decide +kernel

private def box12112_29_gram869_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram869_run0 0 0 2 3 (41425312911852) true).map Grid.toRows)
private def box12112_29_gram869_right : Option (Grid 12) := box12112_29_gram869_rightRows.map Grid.ofRows
private theorem box12112_29_gram869_right_eq : splitChild? row12112Orientation.signs box12112_29_gram869_run0 0 0 2 3 (41425312911852) true = box12112_29_gram869_right := by decide +kernel

private def box12112_29_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram869_left.bind (run row12112Orientation.signs 3 0xb873b362b832))).map Grid.toRows)
private def box12112_29_gram870_run0 : Option (Grid 12) := box12112_29_gram870_run0Rows.map Grid.ofRows
private theorem box12112_29_gram870_run0_eq : (box12112_29_gram869_left.bind (run row12112Orientation.signs 3 0xb873b362b832)) = box12112_29_gram870_run0 := by decide +kernel

private theorem box12112_29_gram870_run : box12112_29_gram869_left.bind (run row12112Orientation.signs 3 0xb873b362b832) = box12112_29_gram870_run0 :=
  box12112_29_gram870_run0_eq

def box12112_29_gram870 : Tree 12 := .close 3 0xb873b362b832
private theorem box12112_29_gram870_checked : box12112_29_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram869_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram870_run (by decide +kernel)

private def box12112_29_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram869_right.bind (run row12112Orientation.signs 32 0xb24343b2b37243212130429732b642a5746572b39273b2637582b372b3627421a2b8429793b69286a8b542a582b372b3b983b8738673b563b263b3729372b3629362b8327632b5327132927172b37283b263b36265322130))).map Grid.toRows)
private def box12112_29_gram871_run0 : Option (Grid 12) := box12112_29_gram871_run0Rows.map Grid.ofRows
private theorem box12112_29_gram871_run0_eq : (box12112_29_gram869_right.bind (run row12112Orientation.signs 32 0xb24343b2b37243212130429732b642a5746572b39273b2637582b372b3627421a2b8429793b69286a8b542a582b372b3b983b8738673b563b263b3729372b3629362b8327632b5327132927172b37283b263b36265322130)) = box12112_29_gram871_run0 := by decide +kernel

private def box12112_29_gram871_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram871_run0.bind (run row12112Orientation.signs 12 0xb24343b2b37243212130429732b642a5746572b39273b263))).map Grid.toRows)
private def box12112_29_gram871_run32 : Option (Grid 12) := box12112_29_gram871_run32Rows.map Grid.ofRows
private theorem box12112_29_gram871_run32_eq : (box12112_29_gram871_run0.bind (run row12112Orientation.signs 12 0xb24343b2b37243212130429732b642a5746572b39273b263)) = box12112_29_gram871_run32 := by decide +kernel

private theorem box12112_29_gram871_run : box12112_29_gram869_right.bind (run row12112Orientation.signs 44 0xb24343b2b37243212130429732b642a5746572b39273b2637582b372b3627421a2b8429793b69286a8b542a582b372b3b983b8738673b563b263b3729372b3629362b8327632b5327132927172b37283b263b36265322130) = box12112_29_gram871_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0xb24343b2b37243212130429732b642a5746572b39273b2637582b372b3627421a2b8429793b69286a8b542a582b372b3b983b8738673b563b263b3729372b3629362b8327632b5327132927172b37283b263b36265322130 box12112_29_gram871_run0_eq (box12112_29_gram871_run32_eq)

def box12112_29_gram871 : Tree 12 := .close 44 0xb24343b2b37243212130429732b642a5746572b39273b2637582b372b3627421a2b8429793b69286a8b542a582b372b3b983b8738673b563b263b3729372b3629362b8327632b5327132927172b37283b263b36265322130
private theorem box12112_29_gram871_checked : box12112_29_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram869_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram871_run (by decide +kernel)

def box12112_29_gram869 : Tree 12 := .split 13 0xb263b372b362b263b372b362b263b3727283b263b3727285b263 2 3 (41425312911852) box12112_29_gram870 box12112_29_gram871
private theorem box12112_29_gram869_checked : box12112_29_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram861_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram869_run box12112_29_gram869_left_eq box12112_29_gram869_right_eq box12112_29_gram870_checked box12112_29_gram871_checked

def box12112_29_gram861 : Tree 12 := .split 5 0xb1737563726376836532 2 8 (-141828560338007) box12112_29_gram862 box12112_29_gram869
private theorem box12112_29_gram861_checked : box12112_29_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram860_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram861_run box12112_29_gram861_left_eq box12112_29_gram861_right_eq box12112_29_gram862_checked box12112_29_gram869_checked

private def box12112_29_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram860_right.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532))).map Grid.toRows)
private def box12112_29_gram872_run0 : Option (Grid 12) := box12112_29_gram872_run0Rows.map Grid.ofRows
private theorem box12112_29_gram872_run0_eq : (box12112_29_gram860_right.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532)) = box12112_29_gram872_run0 := by decide +kernel

private def box12112_29_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_run0.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b67285))).map Grid.toRows)
private def box12112_29_gram872_run32 : Option (Grid 12) := box12112_29_gram872_run32Rows.map Grid.ofRows
private theorem box12112_29_gram872_run32_eq : (box12112_29_gram872_run0.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b67285)) = box12112_29_gram872_run32 := by decide +kernel

private def box12112_29_gram872_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_run32.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6))).map Grid.toRows)
private def box12112_29_gram872_run64 : Option (Grid 12) := box12112_29_gram872_run64Rows.map Grid.ofRows
private theorem box12112_29_gram872_run64_eq : (box12112_29_gram872_run32.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6)) = box12112_29_gram872_run64 := by decide +kernel

private def box12112_29_gram872_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_run64.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563))).map Grid.toRows)
private def box12112_29_gram872_run96 : Option (Grid 12) := box12112_29_gram872_run96Rows.map Grid.ofRows
private theorem box12112_29_gram872_run96_eq : (box12112_29_gram872_run64.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563)) = box12112_29_gram872_run96 := by decide +kernel

private def box12112_29_gram872_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_run96.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583))).map Grid.toRows)
private def box12112_29_gram872_run128 : Option (Grid 12) := box12112_29_gram872_run128Rows.map Grid.ofRows
private theorem box12112_29_gram872_run128_eq : (box12112_29_gram872_run96.bind (run row12112Orientation.signs 32 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583)) = box12112_29_gram872_run128 := by decide +kernel

private def box12112_29_gram872_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_run128.bind (run row12112Orientation.signs 4 0x51baa2b832b65496))).map Grid.toRows)
private def box12112_29_gram872_run160 : Option (Grid 12) := box12112_29_gram872_run160Rows.map Grid.ofRows
private theorem box12112_29_gram872_run160_eq : (box12112_29_gram872_run128.bind (run row12112Orientation.signs 4 0x51baa2b832b65496)) = box12112_29_gram872_run160 := by decide +kernel

private theorem box12112_29_gram872_run : box12112_29_gram860_right.bind (run row12112Orientation.signs 164 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532) = box12112_29_gram872_run160 :=
  run_from_eq row12112Orientation.signs 32 132 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532 box12112_29_gram872_run0_eq (run_from_eq row12112Orientation.signs 32 100 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b67285 box12112_29_gram872_run32_eq (run_from_eq row12112Orientation.signs 32 68 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6 box12112_29_gram872_run64_eq (run_from_eq row12112Orientation.signs 32 36 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563 box12112_29_gram872_run96_eq (run_from_eq row12112Orientation.signs 32 4 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583 box12112_29_gram872_run128_eq (box12112_29_gram872_run160_eq)))))

private def box12112_29_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram872_run160 0 0 2 8 (-147169880591702) false).map Grid.toRows)
private def box12112_29_gram872_left : Option (Grid 12) := box12112_29_gram872_leftRows.map Grid.ofRows
private theorem box12112_29_gram872_left_eq : splitChild? row12112Orientation.signs box12112_29_gram872_run160 0 0 2 8 (-147169880591702) false = box12112_29_gram872_left := by decide +kernel

private def box12112_29_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram872_run160 0 0 2 8 (-147169880591702) true).map Grid.toRows)
private def box12112_29_gram872_right : Option (Grid 12) := box12112_29_gram872_rightRows.map Grid.ofRows
private theorem box12112_29_gram872_right_eq : splitChild? row12112Orientation.signs box12112_29_gram872_run160 0 0 2 8 (-147169880591702) true = box12112_29_gram872_right := by decide +kernel

private def box12112_29_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_left.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130))).map Grid.toRows)
private def box12112_29_gram873_run0 : Option (Grid 12) := box12112_29_gram873_run0Rows.map Grid.ofRows
private theorem box12112_29_gram873_run0_eq : (box12112_29_gram872_left.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130)) = box12112_29_gram873_run0 := by decide +kernel

private theorem box12112_29_gram873_run : box12112_29_gram872_left.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130) = box12112_29_gram873_run0 :=
  box12112_29_gram873_run0_eq

def box12112_29_gram873 : Tree 12 := .close 7 0xb24343b2b37242a1425143212130
private theorem box12112_29_gram873_checked : box12112_29_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram872_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram873_run (by decide +kernel)

private def box12112_29_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram872_right.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130))).map Grid.toRows)
private def box12112_29_gram874_run0 : Option (Grid 12) := box12112_29_gram874_run0Rows.map Grid.ofRows
private theorem box12112_29_gram874_run0_eq : (box12112_29_gram872_right.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130)) = box12112_29_gram874_run0 := by decide +kernel

private theorem box12112_29_gram874_run : box12112_29_gram872_right.bind (run row12112Orientation.signs 7 0xb24343b2b37242a1425143212130) = box12112_29_gram874_run0 :=
  box12112_29_gram874_run0_eq

def box12112_29_gram874 : Tree 12 := .close 7 0xb24343b2b37242a1425143212130
private theorem box12112_29_gram874_checked : box12112_29_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram874_run (by decide +kernel)

def box12112_29_gram872 : Tree 12 := .split 164 0x51baa2b832b6549642a57285a865a165a19482b39583b873b263b37293729172b362b13271326132513242517521213051baa6b853b8a2b893b632b654967285a86582b372b39583b873867392737563b263a25376b2b972b3729372b3627632b5326532b132a132713251322130a6b8a3b853b893b632b6a8b5728582b372b3b583b87386737563b263a25376b2b972b372b362a6327632b5326532a3b853b8a2b832b69286a8b5728582b372b3b87386737563b26376b2b372b3627632b532653253b8a3b732b6728582b372b3b583b8737563b26376b2b372b362b53253b832b67285a26572b3b8737563b263516351b2b372b362b5326532b13261322130a7b853b832b6728576b3b8737563b263b372b362b532728576b37563b263b372b36276b3b263b372b362b263b372b3627285b1737563b2637263b362b3877683b873b263b3626532 2 8 (-147169880591702) box12112_29_gram873 box12112_29_gram874
private theorem box12112_29_gram872_checked : box12112_29_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram860_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram872_run box12112_29_gram872_left_eq box12112_29_gram872_right_eq box12112_29_gram873_checked box12112_29_gram874_checked

def box12112_29_gram860 : Tree 12 := .split 1 0xb263 3 6 (91862013179071) box12112_29_gram861 box12112_29_gram872
theorem box12112_29_gram860_checked : box12112_29_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram859_left = true :=
  Tree.checkToFrom_split_eq box12112_29_gram860_run box12112_29_gram860_left_eq box12112_29_gram860_right_eq box12112_29_gram861_checked box12112_29_gram872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
