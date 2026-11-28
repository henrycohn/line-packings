module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box19.Bounds

/-! # Gram checks for row 12112 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_19_gram860_run : box12112_19_gram840_right.bind (run row12112Orientation.signs 0 0x0) = box12112_19_gram840_right :=
  run_from_zero row12112Orientation.signs 0 box12112_19_gram840_right

private def box12112_19_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram840_right 0 0 2 3 (88502029932276) false).map Grid.toRows)
private def box12112_19_gram860_left : Option (Grid 12) := box12112_19_gram860_leftRows.map Grid.ofRows
private theorem box12112_19_gram860_left_eq : splitChild? row12112Orientation.signs box12112_19_gram840_right 0 0 2 3 (88502029932276) false = box12112_19_gram860_left := by decide +kernel

private def box12112_19_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram840_right 0 0 2 3 (88502029932276) true).map Grid.toRows)
private def box12112_19_gram860_right : Option (Grid 12) := box12112_19_gram860_rightRows.map Grid.ofRows
private theorem box12112_19_gram860_right_eq : splitChild? row12112Orientation.signs box12112_19_gram840_right 0 0 2 3 (88502029932276) true = box12112_19_gram860_right := by decide +kernel

private def box12112_19_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram860_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_19_gram861_run0 : Option (Grid 12) := box12112_19_gram861_run0Rows.map Grid.ofRows
private theorem box12112_19_gram861_run0_eq : (box12112_19_gram860_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_19_gram861_run0 := by decide +kernel

private theorem box12112_19_gram861_run : box12112_19_gram860_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_19_gram861_run0 :=
  box12112_19_gram861_run0_eq

private def box12112_19_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram861_run0 0 0 3 6 (159904417691896) false).map Grid.toRows)
private def box12112_19_gram861_left : Option (Grid 12) := box12112_19_gram861_leftRows.map Grid.ofRows
private theorem box12112_19_gram861_left_eq : splitChild? row12112Orientation.signs box12112_19_gram861_run0 0 0 3 6 (159904417691896) false = box12112_19_gram861_left := by decide +kernel

private def box12112_19_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram861_run0 0 0 3 6 (159904417691896) true).map Grid.toRows)
private def box12112_19_gram861_right : Option (Grid 12) := box12112_19_gram861_rightRows.map Grid.ofRows
private theorem box12112_19_gram861_right_eq : splitChild? row12112Orientation.signs box12112_19_gram861_run0 0 0 3 6 (159904417691896) true = box12112_19_gram861_right := by decide +kernel

private def box12112_19_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram861_left.bind (run row12112Orientation.signs 12 0xb387b873b387b873b362b387b873b263b3628673b2636130))).map Grid.toRows)
private def box12112_19_gram862_run0 : Option (Grid 12) := box12112_19_gram862_run0Rows.map Grid.ofRows
private theorem box12112_19_gram862_run0_eq : (box12112_19_gram861_left.bind (run row12112Orientation.signs 12 0xb387b873b387b873b362b387b873b263b3628673b2636130)) = box12112_19_gram862_run0 := by decide +kernel

private theorem box12112_19_gram862_run : box12112_19_gram861_left.bind (run row12112Orientation.signs 12 0xb387b873b387b873b362b387b873b263b3628673b2636130) = box12112_19_gram862_run0 :=
  box12112_19_gram862_run0_eq

private def box12112_19_gram862_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram862_run0 0 0 2 8 (-69766550867537) false).map Grid.toRows)
private def box12112_19_gram862_left : Option (Grid 12) := box12112_19_gram862_leftRows.map Grid.ofRows
private theorem box12112_19_gram862_left_eq : splitChild? row12112Orientation.signs box12112_19_gram862_run0 0 0 2 8 (-69766550867537) false = box12112_19_gram862_left := by decide +kernel

private def box12112_19_gram862_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram862_run0 0 0 2 8 (-69766550867537) true).map Grid.toRows)
private def box12112_19_gram862_right : Option (Grid 12) := box12112_19_gram862_rightRows.map Grid.ofRows
private theorem box12112_19_gram862_right_eq : splitChild? row12112Orientation.signs box12112_19_gram862_run0 0 0 2 8 (-69766550867537) true = box12112_19_gram862_right := by decide +kernel

private def box12112_19_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram862_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_19_gram863_run0 : Option (Grid 12) := box12112_19_gram863_run0Rows.map Grid.ofRows
private theorem box12112_19_gram863_run0_eq : (box12112_19_gram862_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_19_gram863_run0 := by decide +kernel

private theorem box12112_19_gram863_run : box12112_19_gram862_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_19_gram863_run0 :=
  box12112_19_gram863_run0_eq

private def box12112_19_gram863_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram863_run0 0 0 2 3 (56181675176522) false).map Grid.toRows)
private def box12112_19_gram863_left : Option (Grid 12) := box12112_19_gram863_leftRows.map Grid.ofRows
private theorem box12112_19_gram863_left_eq : splitChild? row12112Orientation.signs box12112_19_gram863_run0 0 0 2 3 (56181675176522) false = box12112_19_gram863_left := by decide +kernel

private def box12112_19_gram863_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram863_run0 0 0 2 3 (56181675176522) true).map Grid.toRows)
private def box12112_19_gram863_right : Option (Grid 12) := box12112_19_gram863_rightRows.map Grid.ofRows
private theorem box12112_19_gram863_right_eq : splitChild? row12112Orientation.signs box12112_19_gram863_run0 0 0 2 3 (56181675176522) true = box12112_19_gram863_right := by decide +kernel

private def box12112_19_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram863_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362))).map Grid.toRows)
private def box12112_19_gram864_run0 : Option (Grid 12) := box12112_19_gram864_run0Rows.map Grid.ofRows
private theorem box12112_19_gram864_run0_eq : (box12112_19_gram863_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362)) = box12112_19_gram864_run0 := by decide +kernel

private theorem box12112_19_gram864_run : box12112_19_gram863_left.bind (run row12112Orientation.signs 8 0x32b6b283b873b362b387b873b263b362) = box12112_19_gram864_run0 :=
  box12112_19_gram864_run0_eq

def box12112_19_gram864 : Tree 12 := .close 8 0x32b6b283b873b362b387b873b263b362
private theorem box12112_19_gram864_checked : box12112_19_gram864.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram863_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram864_run (by decide +kernel)

private def box12112_19_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram863_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628130b173b2638062865381626532613260322130))).map Grid.toRows)
private def box12112_19_gram865_run0 : Option (Grid 12) := box12112_19_gram865_run0Rows.map Grid.ofRows
private theorem box12112_19_gram865_run0_eq : (box12112_19_gram863_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628130b173b2638062865381626532613260322130)) = box12112_19_gram865_run0 := by decide +kernel

private theorem box12112_19_gram865_run : box12112_19_gram863_right.bind (run row12112Orientation.signs 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628130b173b2638062865381626532613260322130) = box12112_19_gram865_run0 :=
  box12112_19_gram865_run0_eq

private def box12112_19_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram865_run0 0 0 3 6 (136115505433924) false).map Grid.toRows)
private def box12112_19_gram865_left : Option (Grid 12) := box12112_19_gram865_leftRows.map Grid.ofRows
private theorem box12112_19_gram865_left_eq : splitChild? row12112Orientation.signs box12112_19_gram865_run0 0 0 3 6 (136115505433924) false = box12112_19_gram865_left := by decide +kernel

private def box12112_19_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram865_run0 0 0 3 6 (136115505433924) true).map Grid.toRows)
private def box12112_19_gram865_right : Option (Grid 12) := box12112_19_gram865_rightRows.map Grid.ofRows
private theorem box12112_19_gram865_right_eq : splitChild? row12112Orientation.signs box12112_19_gram865_run0 0 0 3 6 (136115505433924) true = box12112_19_gram865_right := by decide +kernel

private def box12112_19_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram865_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b362b387b873b263b3625132b3875186b87386737563b2637263b3627632728576837563b2637263516265326132))).map Grid.toRows)
private def box12112_19_gram866_run0 : Option (Grid 12) := box12112_19_gram866_run0Rows.map Grid.ofRows
private theorem box12112_19_gram866_run0_eq : (box12112_19_gram865_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b362b387b873b263b3625132b3875186b87386737563b2637263b3627632728576837563b2637263516265326132)) = box12112_19_gram866_run0 := by decide +kernel

private theorem box12112_19_gram866_run : box12112_19_gram865_left.bind (run row12112Orientation.signs 32 0xb387b873b263b362b387b873b263b387b873b362b387b873b263b3625132b3875186b87386737563b2637263b3627632728576837563b2637263516265326132) = box12112_19_gram866_run0 :=
  box12112_19_gram866_run0_eq

private def box12112_19_gram866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram866_run0 0 0 2 8 (-92719166090921) false).map Grid.toRows)
private def box12112_19_gram866_left : Option (Grid 12) := box12112_19_gram866_leftRows.map Grid.ofRows
private theorem box12112_19_gram866_left_eq : splitChild? row12112Orientation.signs box12112_19_gram866_run0 0 0 2 8 (-92719166090921) false = box12112_19_gram866_left := by decide +kernel

private def box12112_19_gram866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram866_run0 0 0 2 8 (-92719166090921) true).map Grid.toRows)
private def box12112_19_gram866_right : Option (Grid 12) := box12112_19_gram866_rightRows.map Grid.ofRows
private theorem box12112_19_gram866_right_eq : splitChild? row12112Orientation.signs box12112_19_gram866_run0 0 0 2 8 (-92719166090921) true = box12112_19_gram866_right := by decide +kernel

private def box12112_19_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram866_left.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3b873b263b372b362b06290626032927132b6728572b3b263b063b372b3627521728572b3b263b372b3627521728572b3b263b372b36275217285b2635182b362))).map Grid.toRows)
private def box12112_19_gram867_run0 : Option (Grid 12) := box12112_19_gram867_run0Rows.map Grid.ofRows
private theorem box12112_19_gram867_run0_eq : (box12112_19_gram866_left.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3b873b263b372b362b06290626032927132b6728572b3b263b063b372b3627521728572b3b263b372b3627521728572b3b263b372b36275217285b2635182b362)) = box12112_19_gram867_run0 := by decide +kernel

private def box12112_19_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram867_run0.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3))).map Grid.toRows)
private def box12112_19_gram867_run32 : Option (Grid 12) := box12112_19_gram867_run32Rows.map Grid.ofRows
private theorem box12112_19_gram867_run32_eq : (box12112_19_gram867_run0.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3)) = box12112_19_gram867_run32 := by decide +kernel

private def box12112_19_gram867_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram867_run32.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032))).map Grid.toRows)
private def box12112_19_gram867_run64 : Option (Grid 12) := box12112_19_gram867_run64Rows.map Grid.ofRows
private theorem box12112_19_gram867_run64_eq : (box12112_19_gram867_run32.bind (run row12112Orientation.signs 32 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032)) = box12112_19_gram867_run64 := by decide +kernel

private def box12112_19_gram867_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram867_run64.bind (run row12112Orientation.signs 20 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a194))).map Grid.toRows)
private def box12112_19_gram867_run96 : Option (Grid 12) := box12112_19_gram867_run96Rows.map Grid.ofRows
private theorem box12112_19_gram867_run96_eq : (box12112_19_gram867_run64.bind (run row12112Orientation.signs 20 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a194)) = box12112_19_gram867_run96 := by decide +kernel

private theorem box12112_19_gram867_run : box12112_19_gram866_left.bind (run row12112Orientation.signs 116 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3b873b263b372b362b06290626032927132b6728572b3b263b063b372b3627521728572b3b263b372b3627521728572b3b263b372b36275217285b2635182b362) = box12112_19_gram867_run96 :=
  run_from_eq row12112Orientation.signs 32 84 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3b873b263b372b362b06290626032927132b6728572b3b263b063b372b3627521728572b3b263b372b3627521728572b3b263b372b36275217285b2635182b362 box12112_19_gram867_run0_eq (run_from_eq row12112Orientation.signs 32 52 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3 box12112_19_gram867_run32_eq (run_from_eq row12112Orientation.signs 32 20 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032 box12112_19_gram867_run64_eq (box12112_19_gram867_run96_eq)))

def box12112_19_gram867 : Tree 12 := .close 116 0xb1949174748374b2b482845242b1b4514251b421213074ba54ba51baa7b832b6a8b542a5b1a4a19472b3b873b263b372b1729172b362a152b532b43251324321b9802130421053b8a2b832b6a8b542a572b3b873b263b063b5825182b372b36281629062b5326032439140312130a2b893b632b6a8b5b873b263b582b3729172b362b5324391213093b632b672b3b873b263b3729172b36232b672b3b263b372b980213032b672b3b873b263b372b362b06290626032927132b6728572b3b263b063b372b3627521728572b3b263b372b3627521728572b3b263b372b36275217285b2635182b362
private theorem box12112_19_gram867_checked : box12112_19_gram867.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram866_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram867_run (by decide +kernel)

private def box12112_19_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram866_right.bind (run row12112Orientation.signs 1 0xb832))).map Grid.toRows)
private def box12112_19_gram868_run0 : Option (Grid 12) := box12112_19_gram868_run0Rows.map Grid.ofRows
private theorem box12112_19_gram868_run0_eq : (box12112_19_gram866_right.bind (run row12112Orientation.signs 1 0xb832)) = box12112_19_gram868_run0 := by decide +kernel

private theorem box12112_19_gram868_run : box12112_19_gram866_right.bind (run row12112Orientation.signs 1 0xb832) = box12112_19_gram868_run0 :=
  box12112_19_gram868_run0_eq

def box12112_19_gram868 : Tree 12 := .close 1 0xb832
private theorem box12112_19_gram868_checked : box12112_19_gram868.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram866_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram868_run (by decide +kernel)

def box12112_19_gram866 : Tree 12 := .split 32 0xb387b873b263b362b387b873b263b387b873b362b387b873b263b3625132b3875186b87386737563b2637263b3627632728576837563b2637263516265326132 2 8 (-92719166090921) box12112_19_gram867 box12112_19_gram868
private theorem box12112_19_gram866_checked : box12112_19_gram866.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram865_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram866_run box12112_19_gram866_left_eq box12112_19_gram866_right_eq box12112_19_gram867_checked box12112_19_gram868_checked

private def box12112_19_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram865_right.bind (run row12112Orientation.signs 32 0x52b3b583b873b563b263b372b3626521213032b65386b28651867285b87386737563b362653261325132823176217280723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032))).map Grid.toRows)
private def box12112_19_gram869_run0 : Option (Grid 12) := box12112_19_gram869_run0Rows.map Grid.ofRows
private theorem box12112_19_gram869_run0_eq : (box12112_19_gram865_right.bind (run row12112Orientation.signs 32 0x52b3b583b873b563b263b372b3626521213032b65386b28651867285b87386737563b362653261325132823176217280723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032)) = box12112_19_gram869_run0 := by decide +kernel

private def box12112_19_gram869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram869_run0.bind (run row12112Orientation.signs 11 0x52b3b583b873b563b263b372b3626521213032b65386))).map Grid.toRows)
private def box12112_19_gram869_run32 : Option (Grid 12) := box12112_19_gram869_run32Rows.map Grid.ofRows
private theorem box12112_19_gram869_run32_eq : (box12112_19_gram869_run0.bind (run row12112Orientation.signs 11 0x52b3b583b873b563b263b372b3626521213032b65386)) = box12112_19_gram869_run32 := by decide +kernel

private theorem box12112_19_gram869_run : box12112_19_gram865_right.bind (run row12112Orientation.signs 43 0x52b3b583b873b563b263b372b3626521213032b65386b28651867285b87386737563b362653261325132823176217280723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032) = box12112_19_gram869_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x52b3b583b873b563b263b372b3626521213032b65386b28651867285b87386737563b362653261325132823176217280723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032 box12112_19_gram869_run0_eq (box12112_19_gram869_run32_eq)

def box12112_19_gram869 : Tree 12 := .close 43 0x52b3b583b873b563b263b372b3626521213032b65386b28651867285b87386737563b362653261325132823176217280723081302130b38732b6b286518676837083b87370638653b362816251628062653261326032
private theorem box12112_19_gram869_checked : box12112_19_gram869.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram865_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram869_run (by decide +kernel)

def box12112_19_gram865 : Tree 12 := .split 26 0xb387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628130b173b2638062865381626532613260322130 3 6 (136115505433924) box12112_19_gram866 box12112_19_gram869
private theorem box12112_19_gram865_checked : box12112_19_gram865.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram863_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram865_run box12112_19_gram865_left_eq box12112_19_gram865_right_eq box12112_19_gram866_checked box12112_19_gram869_checked

def box12112_19_gram863 : Tree 12 := .split 1 0x6582 2 3 (56181675176522) box12112_19_gram864 box12112_19_gram865
private theorem box12112_19_gram863_checked : box12112_19_gram863.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram862_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram863_run box12112_19_gram863_left_eq box12112_19_gram863_right_eq box12112_19_gram864_checked box12112_19_gram865_checked

private def box12112_19_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram862_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620))).map Grid.toRows)
private def box12112_19_gram870_run0 : Option (Grid 12) := box12112_19_gram870_run0Rows.map Grid.ofRows
private theorem box12112_19_gram870_run0_eq : (box12112_19_gram862_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620)) = box12112_19_gram870_run0 := by decide +kernel

private theorem box12112_19_gram870_run : box12112_19_gram862_right.bind (run row12112Orientation.signs 4 0x32b6b283b8638620) = box12112_19_gram870_run0 :=
  box12112_19_gram870_run0_eq

def box12112_19_gram870 : Tree 12 := .close 4 0x32b6b283b8638620
private theorem box12112_19_gram870_checked : box12112_19_gram870.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram862_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram870_run (by decide +kernel)

def box12112_19_gram862 : Tree 12 := .split 12 0xb387b873b387b873b362b387b873b263b3628673b2636130 2 8 (-69766550867537) box12112_19_gram863 box12112_19_gram870
private theorem box12112_19_gram862_checked : box12112_19_gram862.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram861_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram862_run box12112_19_gram862_left_eq box12112_19_gram862_right_eq box12112_19_gram863_checked box12112_19_gram870_checked

private def box12112_19_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram861_right.bind (run row12112Orientation.signs 3 0x83b7b3868673))).map Grid.toRows)
private def box12112_19_gram871_run0 : Option (Grid 12) := box12112_19_gram871_run0Rows.map Grid.ofRows
private theorem box12112_19_gram871_run0_eq : (box12112_19_gram861_right.bind (run row12112Orientation.signs 3 0x83b7b3868673)) = box12112_19_gram871_run0 := by decide +kernel

private theorem box12112_19_gram871_run : box12112_19_gram861_right.bind (run row12112Orientation.signs 3 0x83b7b3868673) = box12112_19_gram871_run0 :=
  box12112_19_gram871_run0_eq

def box12112_19_gram871 : Tree 12 := .close 3 0x83b7b3868673
private theorem box12112_19_gram871_checked : box12112_19_gram871.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram861_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram871_run (by decide +kernel)

def box12112_19_gram861 : Tree 12 := .split 1 0x6032 3 6 (159904417691896) box12112_19_gram862 box12112_19_gram871
private theorem box12112_19_gram861_checked : box12112_19_gram861.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram860_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram861_run box12112_19_gram861_left_eq box12112_19_gram861_right_eq box12112_19_gram862_checked box12112_19_gram871_checked

private def box12112_19_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram860_right.bind (run row12112Orientation.signs 32 0x728371839162816292718231728371838162823121303210867391628162613292717621213032107283823121303210867381627632613221303210728386737632213061203210728321303210425372302130))).map Grid.toRows)
private def box12112_19_gram872_run0 : Option (Grid 12) := box12112_19_gram872_run0Rows.map Grid.ofRows
private theorem box12112_19_gram872_run0_eq : (box12112_19_gram860_right.bind (run row12112Orientation.signs 32 0x728371839162816292718231728371838162823121303210867391628162613292717621213032107283823121303210867381627632613221303210728386737632213061203210728321303210425372302130)) = box12112_19_gram872_run0 := by decide +kernel

private def box12112_19_gram872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram872_run0.bind (run row12112Orientation.signs 10 0x7283718391628162927182317283718381628231))).map Grid.toRows)
private def box12112_19_gram872_run32 : Option (Grid 12) := box12112_19_gram872_run32Rows.map Grid.ofRows
private theorem box12112_19_gram872_run32_eq : (box12112_19_gram872_run0.bind (run row12112Orientation.signs 10 0x7283718391628162927182317283718381628231)) = box12112_19_gram872_run32 := by decide +kernel

private theorem box12112_19_gram872_run : box12112_19_gram860_right.bind (run row12112Orientation.signs 42 0x728371839162816292718231728371838162823121303210867391628162613292717621213032107283823121303210867381627632613221303210728386737632213061203210728321303210425372302130) = box12112_19_gram872_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x728371839162816292718231728371838162823121303210867391628162613292717621213032107283823121303210867381627632613221303210728386737632213061203210728321303210425372302130 box12112_19_gram872_run0_eq (box12112_19_gram872_run32_eq)

private def box12112_19_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram872_run32 0 0 3 6 (159904417691896) false).map Grid.toRows)
private def box12112_19_gram872_left : Option (Grid 12) := box12112_19_gram872_leftRows.map Grid.ofRows
private theorem box12112_19_gram872_left_eq : splitChild? row12112Orientation.signs box12112_19_gram872_run32 0 0 3 6 (159904417691896) false = box12112_19_gram872_left := by decide +kernel

private def box12112_19_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram872_run32 0 0 3 6 (159904417691896) true).map Grid.toRows)
private def box12112_19_gram872_right : Option (Grid 12) := box12112_19_gram872_rightRows.map Grid.ofRows
private theorem box12112_19_gram872_right_eq : splitChild? row12112Orientation.signs box12112_19_gram872_run32 0 0 3 6 (159904417691896) true = box12112_19_gram872_right := by decide +kernel

private def box12112_19_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram872_left.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194b873b263b362916240314321b1204210b263b06361824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271))).map Grid.toRows)
private def box12112_19_gram873_run0 : Option (Grid 12) := box12112_19_gram873_run0Rows.map Grid.ofRows
private theorem box12112_19_gram873_run0_eq : (box12112_19_gram872_left.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194b873b263b362916240314321b1204210b263b06361824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271)) = box12112_19_gram873_run0 := by decide +kernel

private def box12112_19_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram873_run0.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194))).map Grid.toRows)
private def box12112_19_gram873_run32 : Option (Grid 12) := box12112_19_gram873_run32Rows.map Grid.ofRows
private theorem box12112_19_gram873_run32_eq : (box12112_19_gram873_run0.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194)) = box12112_19_gram873_run32 := by decide +kernel

private def box12112_19_gram873_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram873_run32.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4))).map Grid.toRows)
private def box12112_19_gram873_run64 : Option (Grid 12) := box12112_19_gram873_run64Rows.map Grid.ofRows
private theorem box12112_19_gram873_run64_eq : (box12112_19_gram873_run32.bind (run row12112Orientation.signs 32 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4)) = box12112_19_gram873_run64 := by decide +kernel

private def box12112_19_gram873_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram873_run64.bind (run row12112Orientation.signs 21 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142))).map Grid.toRows)
private def box12112_19_gram873_run96 : Option (Grid 12) := box12112_19_gram873_run96Rows.map Grid.ofRows
private theorem box12112_19_gram873_run96_eq : (box12112_19_gram873_run64.bind (run row12112Orientation.signs 21 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142)) = box12112_19_gram873_run96 := by decide +kernel

private theorem box12112_19_gram873_run : box12112_19_gram872_left.bind (run row12112Orientation.signs 117 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194b873b263b362916240314321b1204210b263b06361824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271) = box12112_19_gram873_run96 :=
  run_from_eq row12112Orientation.signs 32 85 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194b873b263b362916240314321b1204210b263b06361824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271 box12112_19_gram873_run0_eq (run_from_eq row12112Orientation.signs 32 53 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194 box12112_19_gram873_run32_eq (run_from_eq row12112Orientation.signs 32 21 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4 box12112_19_gram873_run64_eq (box12112_19_gram873_run96_eq)))

private def box12112_19_gram873_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram873_run96 0 0 2 8 (-88335439298282) false).map Grid.toRows)
private def box12112_19_gram873_left : Option (Grid 12) := box12112_19_gram873_leftRows.map Grid.ofRows
private theorem box12112_19_gram873_left_eq : splitChild? row12112Orientation.signs box12112_19_gram873_run96 0 0 2 8 (-88335439298282) false = box12112_19_gram873_left := by decide +kernel

private def box12112_19_gram873_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_19_gram873_run96 0 0 2 8 (-88335439298282) true).map Grid.toRows)
private def box12112_19_gram873_right : Option (Grid 12) := box12112_19_gram873_rightRows.map Grid.ofRows
private theorem box12112_19_gram873_right_eq : splitChild? row12112Orientation.signs box12112_19_gram873_run96 0 0 2 8 (-88335439298282) true = box12112_19_gram873_right := by decide +kernel

private def box12112_19_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram873_left.bind (run row12112Orientation.signs 7 0xb172b162b14272b142b1b271b261))).map Grid.toRows)
private def box12112_19_gram874_run0 : Option (Grid 12) := box12112_19_gram874_run0Rows.map Grid.ofRows
private theorem box12112_19_gram874_run0_eq : (box12112_19_gram873_left.bind (run row12112Orientation.signs 7 0xb172b162b14272b142b1b271b261)) = box12112_19_gram874_run0 := by decide +kernel

private theorem box12112_19_gram874_run : box12112_19_gram873_left.bind (run row12112Orientation.signs 7 0xb172b162b14272b142b1b271b261) = box12112_19_gram874_run0 :=
  box12112_19_gram874_run0_eq

def box12112_19_gram874 : Tree 12 := .close 7 0xb172b162b14272b142b1b271b261
private theorem box12112_19_gram874_checked : box12112_19_gram874.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram873_left = true :=
  Tree.checkToFrom_close_eq box12112_19_gram874_run (by decide +kernel)

private def box12112_19_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram873_right.bind (run row12112Orientation.signs 2 0x873272b1))).map Grid.toRows)
private def box12112_19_gram875_run0 : Option (Grid 12) := box12112_19_gram875_run0Rows.map Grid.ofRows
private theorem box12112_19_gram875_run0_eq : (box12112_19_gram873_right.bind (run row12112Orientation.signs 2 0x873272b1)) = box12112_19_gram875_run0 := by decide +kernel

private theorem box12112_19_gram875_run : box12112_19_gram873_right.bind (run row12112Orientation.signs 2 0x873272b1) = box12112_19_gram875_run0 :=
  box12112_19_gram875_run0_eq

def box12112_19_gram875 : Tree 12 := .close 2 0x873272b1
private theorem box12112_19_gram875_checked : box12112_19_gram875.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram873_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram875_run (by decide +kernel)

def box12112_19_gram873 : Tree 12 := .split 117 0x4296b172b142b261b421642142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a1426432b2614031b421432142304296b1a4b172a142b4326432b261403143214230b3874296b1a4b8736482b172b362a142b432b261403143214230b3874296b1a4b87384536482b172b362a142b4326432b261403143214230b387b1a4b8738453b172b362a142b432403143214230b387b873b263b362403143214230b387a194b873b263b362916240314321b1204210b263b06361824391823172314031b3877183b873b362936291628162439192718673b263726393629162613260329271 2 8 (-88335439298282) box12112_19_gram874 box12112_19_gram875
private theorem box12112_19_gram873_checked : box12112_19_gram873.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram872_left = true :=
  Tree.checkToFrom_split_eq box12112_19_gram873_run box12112_19_gram873_left_eq box12112_19_gram873_right_eq box12112_19_gram874_checked box12112_19_gram875_checked

private def box12112_19_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_19_gram872_right.bind (run row12112Orientation.signs 2 0x83b7b386))).map Grid.toRows)
private def box12112_19_gram876_run0 : Option (Grid 12) := box12112_19_gram876_run0Rows.map Grid.ofRows
private theorem box12112_19_gram876_run0_eq : (box12112_19_gram872_right.bind (run row12112Orientation.signs 2 0x83b7b386)) = box12112_19_gram876_run0 := by decide +kernel

private theorem box12112_19_gram876_run : box12112_19_gram872_right.bind (run row12112Orientation.signs 2 0x83b7b386) = box12112_19_gram876_run0 :=
  box12112_19_gram876_run0_eq

def box12112_19_gram876 : Tree 12 := .close 2 0x83b7b386
private theorem box12112_19_gram876_checked : box12112_19_gram876.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram872_right = true :=
  Tree.checkToFrom_close_eq box12112_19_gram876_run (by decide +kernel)

def box12112_19_gram872 : Tree 12 := .split 42 0x728371839162816292718231728371838162823121303210867391628162613292717621213032107283823121303210867381627632613221303210728386737632213061203210728321303210425372302130 3 6 (159904417691896) box12112_19_gram873 box12112_19_gram876
private theorem box12112_19_gram872_checked : box12112_19_gram872.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram860_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram872_run box12112_19_gram872_left_eq box12112_19_gram872_right_eq box12112_19_gram873_checked box12112_19_gram876_checked

def box12112_19_gram860 : Tree 12 := .split 0 0x0 2 3 (88502029932276) box12112_19_gram861 box12112_19_gram872
theorem box12112_19_gram860_checked : box12112_19_gram860.checkToFrom row12112Orientation.signs (fun _ => false) box12112_19_gram840_right = true :=
  Tree.checkToFrom_split_eq box12112_19_gram860_run box12112_19_gram860_left_eq box12112_19_gram860_right_eq box12112_19_gram861_checked box12112_19_gram872_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
