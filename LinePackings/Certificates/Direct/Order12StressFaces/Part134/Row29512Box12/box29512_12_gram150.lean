module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part134.Row29512Box12.Bounds

/-! # Gram checks for row 29512 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29512_12_gram150_run : box29512_12_gram54_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram54_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram54_right

private def box29512_12_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram54_right 0 0 0 8 (164106066822922) false).map Grid.toRows)
private def box29512_12_gram150_left : Option (Grid 12) := box29512_12_gram150_leftRows.map Grid.ofRows
private theorem box29512_12_gram150_left_eq : splitChild? row29512Orientation.signs box29512_12_gram54_right 0 0 0 8 (164106066822922) false = box29512_12_gram150_left := by decide +kernel

private def box29512_12_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram54_right 0 0 0 8 (164106066822922) true).map Grid.toRows)
private def box29512_12_gram150_right : Option (Grid 12) := box29512_12_gram150_rightRows.map Grid.ofRows
private theorem box29512_12_gram150_right_eq : splitChild? row29512Orientation.signs box29512_12_gram54_right 0 0 0 8 (164106066822922) true = box29512_12_gram150_right := by decide +kernel

private def box29512_12_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram150_left.bind (run row29512Orientation.signs 1 0x8130))).map Grid.toRows)
private def box29512_12_gram151_run0 : Option (Grid 12) := box29512_12_gram151_run0Rows.map Grid.ofRows
private theorem box29512_12_gram151_run0_eq : (box29512_12_gram150_left.bind (run row29512Orientation.signs 1 0x8130)) = box29512_12_gram151_run0 := by decide +kernel

private theorem box29512_12_gram151_run : box29512_12_gram150_left.bind (run row29512Orientation.signs 1 0x8130) = box29512_12_gram151_run0 :=
  box29512_12_gram151_run0_eq

private def box29512_12_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram151_run0 0 0 4 8 (-49338460039981) false).map Grid.toRows)
private def box29512_12_gram151_left : Option (Grid 12) := box29512_12_gram151_leftRows.map Grid.ofRows
private theorem box29512_12_gram151_left_eq : splitChild? row29512Orientation.signs box29512_12_gram151_run0 0 0 4 8 (-49338460039981) false = box29512_12_gram151_left := by decide +kernel

private def box29512_12_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram151_run0 0 0 4 8 (-49338460039981) true).map Grid.toRows)
private def box29512_12_gram151_right : Option (Grid 12) := box29512_12_gram151_rightRows.map Grid.ofRows
private theorem box29512_12_gram151_right_eq : splitChild? row29512Orientation.signs box29512_12_gram151_run0 0 0 4 8 (-49338460039981) true = box29512_12_gram151_right := by decide +kernel

private def box29512_12_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram151_left.bind (run row29512Orientation.signs 31 0xa065a684a0845064867264726072548185215021648042808670847064708170217071408720762021876087708280727680874087a4a740a082a2844280))).map Grid.toRows)
private def box29512_12_gram152_run0 : Option (Grid 12) := box29512_12_gram152_run0Rows.map Grid.ofRows
private theorem box29512_12_gram152_run0_eq : (box29512_12_gram151_left.bind (run row29512Orientation.signs 31 0xa065a684a0845064867264726072548185215021648042808670847064708170217071408720762021876087708280727680874087a4a740a082a2844280)) = box29512_12_gram152_run0 := by decide +kernel

private theorem box29512_12_gram152_run : box29512_12_gram151_left.bind (run row29512Orientation.signs 31 0xa065a684a0845064867264726072548185215021648042808670847064708170217071408720762021876087708280727680874087a4a740a082a2844280) = box29512_12_gram152_run0 :=
  box29512_12_gram152_run0_eq

def box29512_12_gram152 : Tree 12 := .close 31 0xa065a684a0845064867264726072548185215021648042808670847064708170217071408720762021876087708280727680874087a4a740a082a2844280
private theorem box29512_12_gram152_checked : box29512_12_gram152.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram151_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram152_run (by decide +kernel)

private def box29512_12_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram151_right.bind (run row29512Orientation.signs 3 0x847242808740))).map Grid.toRows)
private def box29512_12_gram153_run0 : Option (Grid 12) := box29512_12_gram153_run0Rows.map Grid.ofRows
private theorem box29512_12_gram153_run0_eq : (box29512_12_gram151_right.bind (run row29512Orientation.signs 3 0x847242808740)) = box29512_12_gram153_run0 := by decide +kernel

private theorem box29512_12_gram153_run : box29512_12_gram151_right.bind (run row29512Orientation.signs 3 0x847242808740) = box29512_12_gram153_run0 :=
  box29512_12_gram153_run0_eq

def box29512_12_gram153 : Tree 12 := .close 3 0x847242808740
private theorem box29512_12_gram153_checked : box29512_12_gram153.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram151_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram153_run (by decide +kernel)

def box29512_12_gram151 : Tree 12 := .split 1 0x8130 4 8 (-49338460039981) box29512_12_gram152 box29512_12_gram153
private theorem box29512_12_gram151_checked : box29512_12_gram151.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram150_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram151_run box29512_12_gram151_left_eq box29512_12_gram151_right_eq box29512_12_gram152_checked box29512_12_gram153_checked

private theorem box29512_12_gram154_run : box29512_12_gram150_right.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram150_right :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram150_right

private def box29512_12_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram150_right 0 0 4 8 (-49338460039981) false).map Grid.toRows)
private def box29512_12_gram154_left : Option (Grid 12) := box29512_12_gram154_leftRows.map Grid.ofRows
private theorem box29512_12_gram154_left_eq : splitChild? row29512Orientation.signs box29512_12_gram150_right 0 0 4 8 (-49338460039981) false = box29512_12_gram154_left := by decide +kernel

private def box29512_12_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram150_right 0 0 4 8 (-49338460039981) true).map Grid.toRows)
private def box29512_12_gram154_right : Option (Grid 12) := box29512_12_gram154_rightRows.map Grid.ofRows
private theorem box29512_12_gram154_right_eq : splitChild? row29512Orientation.signs box29512_12_gram150_right 0 0 4 8 (-49338460039981) true = box29512_12_gram154_right := by decide +kernel

private theorem box29512_12_gram155_run : box29512_12_gram154_left.bind (run row29512Orientation.signs 0 0x0) = box29512_12_gram154_left :=
  run_from_zero row29512Orientation.signs 0 box29512_12_gram154_left

private def box29512_12_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram154_left 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram155_left : Option (Grid 12) := box29512_12_gram155_leftRows.map Grid.ofRows
private theorem box29512_12_gram155_left_eq : splitChild? row29512Orientation.signs box29512_12_gram154_left 0 0 0 8 (186348308375781) false = box29512_12_gram155_left := by decide +kernel

private def box29512_12_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram154_left 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram155_right : Option (Grid 12) := box29512_12_gram155_rightRows.map Grid.ofRows
private theorem box29512_12_gram155_right_eq : splitChild? row29512Orientation.signs box29512_12_gram154_left 0 0 0 8 (186348308375781) true = box29512_12_gram155_right := by decide +kernel

private def box29512_12_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram155_left.bind (run row29512Orientation.signs 32 0xa1656487618785a67681a651a041504161a5a16554a1a14061877681a04161a5a165a14061877681a04161a5a165a184a084a1876187a087a685a784718487408742428081408130))).map Grid.toRows)
private def box29512_12_gram156_run0 : Option (Grid 12) := box29512_12_gram156_run0Rows.map Grid.ofRows
private theorem box29512_12_gram156_run0_eq : (box29512_12_gram155_left.bind (run row29512Orientation.signs 32 0xa1656487618785a67681a651a041504161a5a16554a1a14061877681a04161a5a165a14061877681a04161a5a165a184a084a1876187a087a685a784718487408742428081408130)) = box29512_12_gram156_run0 := by decide +kernel

private def box29512_12_gram156_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram156_run0.bind (run row29512Orientation.signs 4 0xa1656487618785a6))).map Grid.toRows)
private def box29512_12_gram156_run32 : Option (Grid 12) := box29512_12_gram156_run32Rows.map Grid.ofRows
private theorem box29512_12_gram156_run32_eq : (box29512_12_gram156_run0.bind (run row29512Orientation.signs 4 0xa1656487618785a6)) = box29512_12_gram156_run32 := by decide +kernel

private theorem box29512_12_gram156_run : box29512_12_gram155_left.bind (run row29512Orientation.signs 36 0xa1656487618785a67681a651a041504161a5a16554a1a14061877681a04161a5a165a14061877681a04161a5a165a184a084a1876187a087a685a784718487408742428081408130) = box29512_12_gram156_run32 :=
  run_from_eq row29512Orientation.signs 32 4 0xa1656487618785a67681a651a041504161a5a16554a1a14061877681a04161a5a165a14061877681a04161a5a165a184a084a1876187a087a685a784718487408742428081408130 box29512_12_gram156_run0_eq (box29512_12_gram156_run32_eq)

private def box29512_12_gram156_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram156_run32 0 0 4 8 (-60713609317743) false).map Grid.toRows)
private def box29512_12_gram156_left : Option (Grid 12) := box29512_12_gram156_leftRows.map Grid.ofRows
private theorem box29512_12_gram156_left_eq : splitChild? row29512Orientation.signs box29512_12_gram156_run32 0 0 4 8 (-60713609317743) false = box29512_12_gram156_left := by decide +kernel

private def box29512_12_gram156_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram156_run32 0 0 4 8 (-60713609317743) true).map Grid.toRows)
private def box29512_12_gram156_right : Option (Grid 12) := box29512_12_gram156_rightRows.map Grid.ofRows
private theorem box29512_12_gram156_right_eq : splitChild? row29512Orientation.signs box29512_12_gram156_run32 0 0 4 8 (-60713609317743) true = box29512_12_gram156_right := by decide +kernel

private def box29512_12_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram156_left.bind (run row29512Orientation.signs 25 0x8671876176b996b797b661a581a4978196817681a651a14096b7618761a5a16581a47684a18471846184a084978164818140))).map Grid.toRows)
private def box29512_12_gram157_run0 : Option (Grid 12) := box29512_12_gram157_run0Rows.map Grid.ofRows
private theorem box29512_12_gram157_run0_eq : (box29512_12_gram156_left.bind (run row29512Orientation.signs 25 0x8671876176b996b797b661a581a4978196817681a651a14096b7618761a5a16581a47684a18471846184a084978164818140)) = box29512_12_gram157_run0 := by decide +kernel

private theorem box29512_12_gram157_run : box29512_12_gram156_left.bind (run row29512Orientation.signs 25 0x8671876176b996b797b661a581a4978196817681a651a14096b7618761a5a16581a47684a18471846184a084978164818140) = box29512_12_gram157_run0 :=
  box29512_12_gram157_run0_eq

def box29512_12_gram157 : Tree 12 := .close 25 0x8671876176b996b797b661a581a4978196817681a651a14096b7618761a5a16581a47684a18471846184a084978164818140
private theorem box29512_12_gram157_checked : box29512_12_gram157.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram156_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram157_run (by decide +kernel)

private def box29512_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram156_right.bind (run row29512Orientation.signs 32 0x41939463914363a19481639896b791b781a76487b165a16597817681a740a3406187b586b87661a585a4a7847684a1847184a0846481548154a0874083408140))).map Grid.toRows)
private def box29512_12_gram158_run0 : Option (Grid 12) := box29512_12_gram158_run0Rows.map Grid.ofRows
private theorem box29512_12_gram158_run0_eq : (box29512_12_gram156_right.bind (run row29512Orientation.signs 32 0x41939463914363a19481639896b791b781a76487b165a16597817681a740a3406187b586b87661a585a4a7847684a1847184a0846481548154a0874083408140)) = box29512_12_gram158_run0 := by decide +kernel

private theorem box29512_12_gram158_run : box29512_12_gram156_right.bind (run row29512Orientation.signs 32 0x41939463914363a19481639896b791b781a76487b165a16597817681a740a3406187b586b87661a585a4a7847684a1847184a0846481548154a0874083408140) = box29512_12_gram158_run0 :=
  box29512_12_gram158_run0_eq

def box29512_12_gram158 : Tree 12 := .close 32 0x41939463914363a19481639896b791b781a76487b165a16597817681a740a3406187b586b87661a585a4a7847684a1847184a0846481548154a0874083408140
private theorem box29512_12_gram158_checked : box29512_12_gram158.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram156_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram158_run (by decide +kernel)

def box29512_12_gram156 : Tree 12 := .split 36 0xa1656487618785a67681a651a041504161a5a16554a1a14061877681a04161a5a165a14061877681a04161a5a165a184a084a1876187a087a685a784718487408742428081408130 4 8 (-60713609317743) box29512_12_gram157 box29512_12_gram158
private theorem box29512_12_gram156_checked : box29512_12_gram156.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram155_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram156_run box29512_12_gram156_left_eq box29512_12_gram156_right_eq box29512_12_gram157_checked box29512_12_gram158_checked

private def box29512_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram155_right.bind (run row29512Orientation.signs 2 0x81308320))).map Grid.toRows)
private def box29512_12_gram159_run0 : Option (Grid 12) := box29512_12_gram159_run0Rows.map Grid.ofRows
private theorem box29512_12_gram159_run0_eq : (box29512_12_gram155_right.bind (run row29512Orientation.signs 2 0x81308320)) = box29512_12_gram159_run0 := by decide +kernel

private theorem box29512_12_gram159_run : box29512_12_gram155_right.bind (run row29512Orientation.signs 2 0x81308320) = box29512_12_gram159_run0 :=
  box29512_12_gram159_run0_eq

private def box29512_12_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram159_run0 0 0 4 8 (-60713609317743) false).map Grid.toRows)
private def box29512_12_gram159_left : Option (Grid 12) := box29512_12_gram159_leftRows.map Grid.ofRows
private theorem box29512_12_gram159_left_eq : splitChild? row29512Orientation.signs box29512_12_gram159_run0 0 0 4 8 (-60713609317743) false = box29512_12_gram159_left := by decide +kernel

private def box29512_12_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram159_run0 0 0 4 8 (-60713609317743) true).map Grid.toRows)
private def box29512_12_gram159_right : Option (Grid 12) := box29512_12_gram159_rightRows.map Grid.ofRows
private theorem box29512_12_gram159_right_eq : splitChild? row29512Orientation.signs box29512_12_gram159_run0 0 0 4 8 (-60713609317743) true = box29512_12_gram159_right := by decide +kernel

private def box29512_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram159_left.bind (run row29512Orientation.signs 2 0x87424280))).map Grid.toRows)
private def box29512_12_gram160_run0 : Option (Grid 12) := box29512_12_gram160_run0Rows.map Grid.ofRows
private theorem box29512_12_gram160_run0_eq : (box29512_12_gram159_left.bind (run row29512Orientation.signs 2 0x87424280)) = box29512_12_gram160_run0 := by decide +kernel

private theorem box29512_12_gram160_run : box29512_12_gram159_left.bind (run row29512Orientation.signs 2 0x87424280) = box29512_12_gram160_run0 :=
  box29512_12_gram160_run0_eq

private def box29512_12_gram160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram160_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram160_left : Option (Grid 12) := box29512_12_gram160_leftRows.map Grid.ofRows
private theorem box29512_12_gram160_left_eq : splitChild? row29512Orientation.signs box29512_12_gram160_run0 0 0 0 8 (197469429152210) false = box29512_12_gram160_left := by decide +kernel

private def box29512_12_gram160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram160_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram160_right : Option (Grid 12) := box29512_12_gram160_rightRows.map Grid.ofRows
private theorem box29512_12_gram160_right_eq : splitChild? row29512Orientation.signs box29512_12_gram160_run0 0 0 0 8 (197469429152210) true = box29512_12_gram160_right := by decide +kernel

private def box29512_12_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram160_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b6768496b7648797b696817681648161a5a18497816487a1876187a685a78471847682428087408140))).map Grid.toRows)
private def box29512_12_gram161_run0 : Option (Grid 12) := box29512_12_gram161_run0Rows.map Grid.ofRows
private theorem box29512_12_gram161_run0_eq : (box29512_12_gram160_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b6768496b7648797b696817681648161a5a18497816487a1876187a685a78471847682428087408140)) = box29512_12_gram161_run0 := by decide +kernel

private theorem box29512_12_gram161_run : box29512_12_gram160_left.bind (run row29512Orientation.signs 26 0x84728762867176b996b797b6768496b7648797b696817681648161a5a18497816487a1876187a685a78471847682428087408140) = box29512_12_gram161_run0 :=
  box29512_12_gram161_run0_eq

def box29512_12_gram161 : Tree 12 := .close 26 0x84728762867176b996b797b6768496b7648797b696817681648161a5a18497816487a1876187a685a78471847682428087408140
private theorem box29512_12_gram161_checked : box29512_12_gram161.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram160_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram161_run (by decide +kernel)

private def box29512_12_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram160_right.bind (run row29512Orientation.signs 14 0x648776846481648761a5a1847681a1876187a685a784718487408140))).map Grid.toRows)
private def box29512_12_gram162_run0 : Option (Grid 12) := box29512_12_gram162_run0Rows.map Grid.ofRows
private theorem box29512_12_gram162_run0_eq : (box29512_12_gram160_right.bind (run row29512Orientation.signs 14 0x648776846481648761a5a1847681a1876187a685a784718487408140)) = box29512_12_gram162_run0 := by decide +kernel

private theorem box29512_12_gram162_run : box29512_12_gram160_right.bind (run row29512Orientation.signs 14 0x648776846481648761a5a1847681a1876187a685a784718487408140) = box29512_12_gram162_run0 :=
  box29512_12_gram162_run0_eq

private def box29512_12_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram162_run0 0 0 4 8 (-66401183956624) false).map Grid.toRows)
private def box29512_12_gram162_left : Option (Grid 12) := box29512_12_gram162_leftRows.map Grid.ofRows
private theorem box29512_12_gram162_left_eq : splitChild? row29512Orientation.signs box29512_12_gram162_run0 0 0 4 8 (-66401183956624) false = box29512_12_gram162_left := by decide +kernel

private def box29512_12_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram162_run0 0 0 4 8 (-66401183956624) true).map Grid.toRows)
private def box29512_12_gram162_right : Option (Grid 12) := box29512_12_gram162_rightRows.map Grid.ofRows
private theorem box29512_12_gram162_right_eq : splitChild? row29512Orientation.signs box29512_12_gram162_run0 0 0 4 8 (-66401183956624) true = box29512_12_gram162_right := by decide +kernel

private def box29512_12_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram162_left.bind (run row29512Orientation.signs 28 0x8764647264818671876176b996b797b676b996b797b6768497819681648196b7648761a57684a18471846184918397816481428083408140))).map Grid.toRows)
private def box29512_12_gram163_run0 : Option (Grid 12) := box29512_12_gram163_run0Rows.map Grid.ofRows
private theorem box29512_12_gram163_run0_eq : (box29512_12_gram162_left.bind (run row29512Orientation.signs 28 0x8764647264818671876176b996b797b676b996b797b6768497819681648196b7648761a57684a18471846184918397816481428083408140)) = box29512_12_gram163_run0 := by decide +kernel

private theorem box29512_12_gram163_run : box29512_12_gram162_left.bind (run row29512Orientation.signs 28 0x8764647264818671876176b996b797b676b996b797b6768497819681648196b7648761a57684a18471846184918397816481428083408140) = box29512_12_gram163_run0 :=
  box29512_12_gram163_run0_eq

def box29512_12_gram163 : Tree 12 := .close 28 0x8764647264818671876176b996b797b676b996b797b6768497819681648196b7648761a57684a18471846184918397816481428083408140
private theorem box29512_12_gram163_checked : box29512_12_gram163.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram162_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram163_run (by decide +kernel)

private def box29512_12_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram162_right.bind (run row29512Orientation.signs 19 0x867176b996b797b6768497819681648196b761a57684a1847184618491839781874083408140))).map Grid.toRows)
private def box29512_12_gram164_run0 : Option (Grid 12) := box29512_12_gram164_run0Rows.map Grid.ofRows
private theorem box29512_12_gram164_run0_eq : (box29512_12_gram162_right.bind (run row29512Orientation.signs 19 0x867176b996b797b6768497819681648196b761a57684a1847184618491839781874083408140)) = box29512_12_gram164_run0 := by decide +kernel

private theorem box29512_12_gram164_run : box29512_12_gram162_right.bind (run row29512Orientation.signs 19 0x867176b996b797b6768497819681648196b761a57684a1847184618491839781874083408140) = box29512_12_gram164_run0 :=
  box29512_12_gram164_run0_eq

def box29512_12_gram164 : Tree 12 := .close 19 0x867176b996b797b6768497819681648196b761a57684a1847184618491839781874083408140
private theorem box29512_12_gram164_checked : box29512_12_gram164.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram162_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram164_run (by decide +kernel)

def box29512_12_gram162 : Tree 12 := .split 14 0x648776846481648761a5a1847681a1876187a685a784718487408140 4 8 (-66401183956624) box29512_12_gram163 box29512_12_gram164
private theorem box29512_12_gram162_checked : box29512_12_gram162.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram160_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram162_run box29512_12_gram162_left_eq box29512_12_gram162_right_eq box29512_12_gram163_checked box29512_12_gram164_checked

def box29512_12_gram160 : Tree 12 := .split 2 0x87424280 0 8 (197469429152210) box29512_12_gram161 box29512_12_gram162
private theorem box29512_12_gram160_checked : box29512_12_gram160.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram159_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram160_run box29512_12_gram160_left_eq box29512_12_gram160_right_eq box29512_12_gram161_checked box29512_12_gram162_checked

private def box29512_12_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram159_right.bind (run row29512Orientation.signs 7 0xa187a78471848740874242808140))).map Grid.toRows)
private def box29512_12_gram165_run0 : Option (Grid 12) := box29512_12_gram165_run0Rows.map Grid.ofRows
private theorem box29512_12_gram165_run0_eq : (box29512_12_gram159_right.bind (run row29512Orientation.signs 7 0xa187a78471848740874242808140)) = box29512_12_gram165_run0 := by decide +kernel

private theorem box29512_12_gram165_run : box29512_12_gram159_right.bind (run row29512Orientation.signs 7 0xa187a78471848740874242808140) = box29512_12_gram165_run0 :=
  box29512_12_gram165_run0_eq

private def box29512_12_gram165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram165_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram165_left : Option (Grid 12) := box29512_12_gram165_leftRows.map Grid.ofRows
private theorem box29512_12_gram165_left_eq : splitChild? row29512Orientation.signs box29512_12_gram165_run0 0 0 0 8 (197469429152210) false = box29512_12_gram165_left := by decide +kernel

private def box29512_12_gram165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram165_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram165_right : Option (Grid 12) := box29512_12_gram165_rightRows.map Grid.ofRows
private theorem box29512_12_gram165_right_eq : splitChild? row29512Orientation.signs box29512_12_gram165_run0 0 0 0 8 (197469429152210) true = box29512_12_gram165_right := by decide +kernel

private def box29512_12_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram165_left.bind (run row29512Orientation.signs 21 0x76b996b797b69681768196b761a5a1849143a67297819481a1876187a284718491437682948187408140))).map Grid.toRows)
private def box29512_12_gram166_run0 : Option (Grid 12) := box29512_12_gram166_run0Rows.map Grid.ofRows
private theorem box29512_12_gram166_run0_eq : (box29512_12_gram165_left.bind (run row29512Orientation.signs 21 0x76b996b797b69681768196b761a5a1849143a67297819481a1876187a284718491437682948187408140)) = box29512_12_gram166_run0 := by decide +kernel

private theorem box29512_12_gram166_run : box29512_12_gram165_left.bind (run row29512Orientation.signs 21 0x76b996b797b69681768196b761a5a1849143a67297819481a1876187a284718491437682948187408140) = box29512_12_gram166_run0 :=
  box29512_12_gram166_run0_eq

def box29512_12_gram166 : Tree 12 := .close 21 0x76b996b797b69681768196b761a5a1849143a67297819481a1876187a284718491437682948187408140
private theorem box29512_12_gram166_checked : box29512_12_gram166.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram165_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram166_run (by decide +kernel)

private def box29512_12_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram165_right.bind (run row29512Orientation.signs 5 0x6487768161a5a1848140))).map Grid.toRows)
private def box29512_12_gram167_run0 : Option (Grid 12) := box29512_12_gram167_run0Rows.map Grid.ofRows
private theorem box29512_12_gram167_run0_eq : (box29512_12_gram165_right.bind (run row29512Orientation.signs 5 0x6487768161a5a1848140)) = box29512_12_gram167_run0 := by decide +kernel

private theorem box29512_12_gram167_run : box29512_12_gram165_right.bind (run row29512Orientation.signs 5 0x6487768161a5a1848140) = box29512_12_gram167_run0 :=
  box29512_12_gram167_run0_eq

private def box29512_12_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram167_run0 0 0 4 8 (-55026034678862) false).map Grid.toRows)
private def box29512_12_gram167_left : Option (Grid 12) := box29512_12_gram167_leftRows.map Grid.ofRows
private theorem box29512_12_gram167_left_eq : splitChild? row29512Orientation.signs box29512_12_gram167_run0 0 0 4 8 (-55026034678862) false = box29512_12_gram167_left := by decide +kernel

private def box29512_12_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram167_run0 0 0 4 8 (-55026034678862) true).map Grid.toRows)
private def box29512_12_gram167_right : Option (Grid 12) := box29512_12_gram167_rightRows.map Grid.ofRows
private theorem box29512_12_gram167_right_eq : splitChild? row29512Orientation.signs box29512_12_gram167_run0 0 0 4 8 (-55026034678862) true = box29512_12_gram167_right := by decide +kernel

private def box29512_12_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram167_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b761a5a6847684a1847184618491439781948164818140))).map Grid.toRows)
private def box29512_12_gram168_run0 : Option (Grid 12) := box29512_12_gram168_run0Rows.map Grid.ofRows
private theorem box29512_12_gram168_run0_eq : (box29512_12_gram167_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b761a5a6847684a1847184618491439781948164818140)) = box29512_12_gram168_run0 := by decide +kernel

private theorem box29512_12_gram168_run : box29512_12_gram167_left.bind (run row29512Orientation.signs 19 0x76b996b797b6768497819681648196b761a5a6847684a1847184618491439781948164818140) = box29512_12_gram168_run0 :=
  box29512_12_gram168_run0_eq

def box29512_12_gram168 : Tree 12 := .close 19 0x76b996b797b6768497819681648196b761a5a6847684a1847184618491439781948164818140
private theorem box29512_12_gram168_checked : box29512_12_gram168.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram167_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram168_run (by decide +kernel)

private def box29512_12_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram167_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648161a5a184718461849183874083408140))).map Grid.toRows)
private def box29512_12_gram169_run0 : Option (Grid 12) := box29512_12_gram169_run0Rows.map Grid.ofRows
private theorem box29512_12_gram169_run0_eq : (box29512_12_gram167_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648161a5a184718461849183874083408140)) = box29512_12_gram169_run0 := by decide +kernel

private theorem box29512_12_gram169_run : box29512_12_gram167_right.bind (run row29512Orientation.signs 15 0x76b996b797b6768497819681648161a5a184718461849183874083408140) = box29512_12_gram169_run0 :=
  box29512_12_gram169_run0_eq

def box29512_12_gram169 : Tree 12 := .close 15 0x76b996b797b6768497819681648161a5a184718461849183874083408140
private theorem box29512_12_gram169_checked : box29512_12_gram169.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram167_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram169_run (by decide +kernel)

def box29512_12_gram167 : Tree 12 := .split 5 0x6487768161a5a1848140 4 8 (-55026034678862) box29512_12_gram168 box29512_12_gram169
private theorem box29512_12_gram167_checked : box29512_12_gram167.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram165_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram167_run box29512_12_gram167_left_eq box29512_12_gram167_right_eq box29512_12_gram168_checked box29512_12_gram169_checked

def box29512_12_gram165 : Tree 12 := .split 7 0xa187a78471848740874242808140 0 8 (197469429152210) box29512_12_gram166 box29512_12_gram167
private theorem box29512_12_gram165_checked : box29512_12_gram165.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram159_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram165_run box29512_12_gram165_left_eq box29512_12_gram165_right_eq box29512_12_gram166_checked box29512_12_gram167_checked

def box29512_12_gram159 : Tree 12 := .split 2 0x81308320 4 8 (-60713609317743) box29512_12_gram160 box29512_12_gram165
private theorem box29512_12_gram159_checked : box29512_12_gram159.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram155_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram159_run box29512_12_gram159_left_eq box29512_12_gram159_right_eq box29512_12_gram160_checked box29512_12_gram165_checked

def box29512_12_gram155 : Tree 12 := .split 0 0x0 0 8 (186348308375781) box29512_12_gram156 box29512_12_gram159
private theorem box29512_12_gram155_checked : box29512_12_gram155.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram154_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram155_run box29512_12_gram155_left_eq box29512_12_gram155_right_eq box29512_12_gram156_checked box29512_12_gram159_checked

private def box29512_12_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram154_right.bind (run row29512Orientation.signs 6 0x50a364a8a084837487424280))).map Grid.toRows)
private def box29512_12_gram170_run0 : Option (Grid 12) := box29512_12_gram170_run0Rows.map Grid.ofRows
private theorem box29512_12_gram170_run0_eq : (box29512_12_gram154_right.bind (run row29512Orientation.signs 6 0x50a364a8a084837487424280)) = box29512_12_gram170_run0 := by decide +kernel

private theorem box29512_12_gram170_run : box29512_12_gram154_right.bind (run row29512Orientation.signs 6 0x50a364a8a084837487424280) = box29512_12_gram170_run0 :=
  box29512_12_gram170_run0_eq

private def box29512_12_gram170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram170_run0 0 0 0 8 (186348308375781) false).map Grid.toRows)
private def box29512_12_gram170_left : Option (Grid 12) := box29512_12_gram170_leftRows.map Grid.ofRows
private theorem box29512_12_gram170_left_eq : splitChild? row29512Orientation.signs box29512_12_gram170_run0 0 0 0 8 (186348308375781) false = box29512_12_gram170_left := by decide +kernel

private def box29512_12_gram170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram170_run0 0 0 0 8 (186348308375781) true).map Grid.toRows)
private def box29512_12_gram170_right : Option (Grid 12) := box29512_12_gram170_rightRows.map Grid.ofRows
private theorem box29512_12_gram170_right_eq : splitChild? row29512Orientation.signs box29512_12_gram170_run0 0 0 0 8 (186348308375781) true = box29512_12_gram170_right := by decide +kernel

private def box29512_12_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram170_left.bind (run row29512Orientation.signs 32 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072978194818470817086407340a1408140b4976487a187b276718470846084a7827682a08280729781948184708740a284a2536482874242803280834081408130))).map Grid.toRows)
private def box29512_12_gram171_run0 : Option (Grid 12) := box29512_12_gram171_run0Rows.map Grid.ofRows
private theorem box29512_12_gram171_run0_eq : (box29512_12_gram170_left.bind (run row29512Orientation.signs 32 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072978194818470817086407340a1408140b4976487a187b276718470846084a7827682a08280729781948184708740a284a2536482874242803280834081408130)) = box29512_12_gram171_run0 := by decide +kernel

private def box29512_12_gram171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram171_run0.bind (run row29512Orientation.signs 19 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072))).map Grid.toRows)
private def box29512_12_gram171_run32 : Option (Grid 12) := box29512_12_gram171_run32Rows.map Grid.ofRows
private theorem box29512_12_gram171_run32_eq : (box29512_12_gram171_run0.bind (run row29512Orientation.signs 19 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072)) = box29512_12_gram171_run32 := by decide +kernel

private theorem box29512_12_gram171_run : box29512_12_gram170_left.bind (run row29512Orientation.signs 51 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072978194818470817086407340a1408140b4976487a187b276718470846084a7827682a08280729781948184708740a284a2536482874242803280834081408130) = box29512_12_gram171_run32 :=
  run_from_eq row29512Orientation.signs 32 19 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072978194818470817086407340a1408140b4976487a187b276718470846084a7827682a08280729781948184708740a284a2536482874242803280834081408130 box29512_12_gram171_run0_eq (box29512_12_gram171_run32_eq)

def box29512_12_gram171 : Tree 12 := .close 51 0x97b697817620961096b790b76187b07661a5b09471847084b0649473917390437682b0726072978194818470817086407340a1408140b4976487a187b276718470846084a7827682a08280729781948184708740a284a2536482874242803280834081408130
private theorem box29512_12_gram171_checked : box29512_12_gram171.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram170_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram171_run (by decide +kernel)

private def box29512_12_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram170_right.bind (run row29512Orientation.signs 16 0x64877682874087a4a74061846084a082a284a253648242803280834081308320))).map Grid.toRows)
private def box29512_12_gram172_run0 : Option (Grid 12) := box29512_12_gram172_run0Rows.map Grid.ofRows
private theorem box29512_12_gram172_run0_eq : (box29512_12_gram170_right.bind (run row29512Orientation.signs 16 0x64877682874087a4a74061846084a082a284a253648242803280834081308320)) = box29512_12_gram172_run0 := by decide +kernel

private theorem box29512_12_gram172_run : box29512_12_gram170_right.bind (run row29512Orientation.signs 16 0x64877682874087a4a74061846084a082a284a253648242803280834081308320) = box29512_12_gram172_run0 :=
  box29512_12_gram172_run0_eq

private def box29512_12_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram172_run0 0 0 4 8 (-37963310762220) false).map Grid.toRows)
private def box29512_12_gram172_left : Option (Grid 12) := box29512_12_gram172_leftRows.map Grid.ofRows
private theorem box29512_12_gram172_left_eq : splitChild? row29512Orientation.signs box29512_12_gram172_run0 0 0 4 8 (-37963310762220) false = box29512_12_gram172_left := by decide +kernel

private def box29512_12_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram172_run0 0 0 4 8 (-37963310762220) true).map Grid.toRows)
private def box29512_12_gram172_right : Option (Grid 12) := box29512_12_gram172_rightRows.map Grid.ofRows
private theorem box29512_12_gram172_right_eq : splitChild? row29512Orientation.signs box29512_12_gram172_run0 0 0 4 8 (-37963310762220) true = box29512_12_gram172_right := by decide +kernel

private def box29512_12_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram172_left.bind (run row29512Orientation.signs 13 0x61a5a140a130a084a374a0826072a784a2847184708442808140))).map Grid.toRows)
private def box29512_12_gram173_run0 : Option (Grid 12) := box29512_12_gram173_run0Rows.map Grid.ofRows
private theorem box29512_12_gram173_run0_eq : (box29512_12_gram172_left.bind (run row29512Orientation.signs 13 0x61a5a140a130a084a374a0826072a784a2847184708442808140)) = box29512_12_gram173_run0 := by decide +kernel

private theorem box29512_12_gram173_run : box29512_12_gram172_left.bind (run row29512Orientation.signs 13 0x61a5a140a130a084a374a0826072a784a2847184708442808140) = box29512_12_gram173_run0 :=
  box29512_12_gram173_run0_eq

private def box29512_12_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram173_run0 0 0 0 8 (197469429152210) false).map Grid.toRows)
private def box29512_12_gram173_left : Option (Grid 12) := box29512_12_gram173_leftRows.map Grid.ofRows
private theorem box29512_12_gram173_left_eq : splitChild? row29512Orientation.signs box29512_12_gram173_run0 0 0 0 8 (197469429152210) false = box29512_12_gram173_left := by decide +kernel

private def box29512_12_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29512Orientation.signs box29512_12_gram173_run0 0 0 0 8 (197469429152210) true).map Grid.toRows)
private def box29512_12_gram173_right : Option (Grid 12) := box29512_12_gram173_rightRows.map Grid.ofRows
private theorem box29512_12_gram173_right_eq : splitChild? row29512Orientation.signs box29512_12_gram173_run0 0 0 0 8 (197469429152210) true = box29512_12_gram173_right := by decide +kernel

private def box29512_12_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram173_left.bind (run row29512Orientation.signs 15 0x76b996b797b69681768196b7618761a5a184914397817681948187408140))).map Grid.toRows)
private def box29512_12_gram174_run0 : Option (Grid 12) := box29512_12_gram174_run0Rows.map Grid.ofRows
private theorem box29512_12_gram174_run0_eq : (box29512_12_gram173_left.bind (run row29512Orientation.signs 15 0x76b996b797b69681768196b7618761a5a184914397817681948187408140)) = box29512_12_gram174_run0 := by decide +kernel

private theorem box29512_12_gram174_run : box29512_12_gram173_left.bind (run row29512Orientation.signs 15 0x76b996b797b69681768196b7618761a5a184914397817681948187408140) = box29512_12_gram174_run0 :=
  box29512_12_gram174_run0_eq

def box29512_12_gram174 : Tree 12 := .close 15 0x76b996b797b69681768196b7618761a5a184914397817681948187408140
private theorem box29512_12_gram174_checked : box29512_12_gram174.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram173_left = true :=
  Tree.checkToFrom_close_eq box29512_12_gram174_run (by decide +kernel)

private def box29512_12_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram173_right.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094a28461849084b174b06452a391439043968194819281214042a896b7b497648761a57684a284a18471846184b084a25391439781948164814280328083408140))).map Grid.toRows)
private def box29512_12_gram175_run0 : Option (Grid 12) := box29512_12_gram175_run0Rows.map Grid.ofRows
private theorem box29512_12_gram175_run0_eq : (box29512_12_gram173_right.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094a28461849084b174b06452a391439043968194819281214042a896b7b497648761a57684a284a18471846184b084a25391439781948164814280328083408140)) = box29512_12_gram175_run0 := by decide +kernel

private def box29512_12_gram175_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram175_run0.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094))).map Grid.toRows)
private def box29512_12_gram175_run32 : Option (Grid 12) := box29512_12_gram175_run32Rows.map Grid.ofRows
private theorem box29512_12_gram175_run32_eq : (box29512_12_gram175_run0.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094)) = box29512_12_gram175_run32 := by decide +kernel

private def box29512_12_gram175_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram175_run32.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197))).map Grid.toRows)
private def box29512_12_gram175_run64 : Option (Grid 12) := box29512_12_gram175_run64Rows.map Grid.ofRows
private theorem box29512_12_gram175_run64_eq : (box29512_12_gram175_run32.bind (run row29512Orientation.signs 32 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197)) = box29512_12_gram175_run64 := by decide +kernel

private def box29512_12_gram175_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram175_run64.bind (run row29512Orientation.signs 13 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165))).map Grid.toRows)
private def box29512_12_gram175_run96 : Option (Grid 12) := box29512_12_gram175_run96Rows.map Grid.ofRows
private theorem box29512_12_gram175_run96_eq : (box29512_12_gram175_run64.bind (run row29512Orientation.signs 13 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165)) = box29512_12_gram175_run96 := by decide +kernel

private theorem box29512_12_gram175_run : box29512_12_gram173_right.bind (run row29512Orientation.signs 109 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094a28461849084b174b06452a391439043968194819281214042a896b7b497648761a57684a284a18471846184b084a25391439781948164814280328083408140) = box29512_12_gram175_run96 :=
  run_from_eq row29512Orientation.signs 32 77 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094a28461849084b174b06452a391439043968194819281214042a896b7b497648761a57684a284a18471846184b084a25391439781948164814280328083408140 box29512_12_gram175_run0_eq (run_from_eq row29512Orientation.signs 32 45 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094 box29512_12_gram175_run32_eq (run_from_eq row29512Orientation.signs 32 13 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197 box29512_12_gram175_run64_eq (box29512_12_gram175_run96_eq)))

def box29512_12_gram175 : Tree 12 := .close 109 0x903191b790b7b165b084b53297b1b891b281b271b071b398b165b864b8919781b521b470b198b165b891b271b521b198b165b094b864b5212190b470b170b276b165b0947684b06452a3914390439481b871b2715321b470b197b586b094a284b084b864b47042a8b094b0849084b86485a352a353212190b4706487b0947684b18452a3a2539143904397819481648153212190b470b896b094a28461849084b174b06452a391439043968194819281214042a896b7b497648761a57684a284a18471846184b084a25391439781948164814280328083408140
private theorem box29512_12_gram175_checked : box29512_12_gram175.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram173_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram175_run (by decide +kernel)

def box29512_12_gram173 : Tree 12 := .split 13 0x61a5a140a130a084a374a0826072a784a2847184708442808140 0 8 (197469429152210) box29512_12_gram174 box29512_12_gram175
private theorem box29512_12_gram173_checked : box29512_12_gram173.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram172_left = true :=
  Tree.checkToFrom_split_eq box29512_12_gram173_run box29512_12_gram173_left_eq box29512_12_gram173_right_eq box29512_12_gram174_checked box29512_12_gram175_checked

private def box29512_12_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29512_12_gram172_right.bind (run row29512Orientation.signs 28 0x842042a8a2535321325052a6a684a284a3746482504150214270217064a854a842a8218785a6a784a6847184708485a36481874083408140))).map Grid.toRows)
private def box29512_12_gram176_run0 : Option (Grid 12) := box29512_12_gram176_run0Rows.map Grid.ofRows
private theorem box29512_12_gram176_run0_eq : (box29512_12_gram172_right.bind (run row29512Orientation.signs 28 0x842042a8a2535321325052a6a684a284a3746482504150214270217064a854a842a8218785a6a784a6847184708485a36481874083408140)) = box29512_12_gram176_run0 := by decide +kernel

private theorem box29512_12_gram176_run : box29512_12_gram172_right.bind (run row29512Orientation.signs 28 0x842042a8a2535321325052a6a684a284a3746482504150214270217064a854a842a8218785a6a784a6847184708485a36481874083408140) = box29512_12_gram176_run0 :=
  box29512_12_gram176_run0_eq

def box29512_12_gram176 : Tree 12 := .close 28 0x842042a8a2535321325052a6a684a284a3746482504150214270217064a854a842a8218785a6a784a6847184708485a36481874083408140
private theorem box29512_12_gram176_checked : box29512_12_gram176.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram172_right = true :=
  Tree.checkToFrom_close_eq box29512_12_gram176_run (by decide +kernel)

def box29512_12_gram172 : Tree 12 := .split 16 0x64877682874087a4a74061846084a082a284a253648242803280834081308320 4 8 (-37963310762220) box29512_12_gram173 box29512_12_gram176
private theorem box29512_12_gram172_checked : box29512_12_gram172.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram170_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram172_run box29512_12_gram172_left_eq box29512_12_gram172_right_eq box29512_12_gram173_checked box29512_12_gram176_checked

def box29512_12_gram170 : Tree 12 := .split 6 0x50a364a8a084837487424280 0 8 (186348308375781) box29512_12_gram171 box29512_12_gram172
private theorem box29512_12_gram170_checked : box29512_12_gram170.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram154_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram170_run box29512_12_gram170_left_eq box29512_12_gram170_right_eq box29512_12_gram171_checked box29512_12_gram172_checked

def box29512_12_gram154 : Tree 12 := .split 0 0x0 4 8 (-49338460039981) box29512_12_gram155 box29512_12_gram170
private theorem box29512_12_gram154_checked : box29512_12_gram154.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram150_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram154_run box29512_12_gram154_left_eq box29512_12_gram154_right_eq box29512_12_gram155_checked box29512_12_gram170_checked

def box29512_12_gram150 : Tree 12 := .split 0 0x0 0 8 (164106066822922) box29512_12_gram151 box29512_12_gram154
theorem box29512_12_gram150_checked : box29512_12_gram150.checkToFrom row29512Orientation.signs (fun _ => false) box29512_12_gram54_right = true :=
  Tree.checkToFrom_split_eq box29512_12_gram150_run box29512_12_gram150_left_eq box29512_12_gram150_right_eq box29512_12_gram151_checked box29512_12_gram154_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
