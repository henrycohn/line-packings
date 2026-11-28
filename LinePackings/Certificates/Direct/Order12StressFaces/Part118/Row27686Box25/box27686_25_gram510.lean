module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram494_right.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_25_gram510_run0 : Option (Grid 12) := box27686_25_gram510_run0Rows.map Grid.ofRows
private theorem box27686_25_gram510_run0_eq : (box27686_25_gram494_right.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_25_gram510_run0 := by decide +kernel

private theorem box27686_25_gram510_run : box27686_25_gram494_right.bind (run row27686Orientation.signs 1 0x87a1) = box27686_25_gram510_run0 :=
  box27686_25_gram510_run0_eq

private def box27686_25_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram510_run0 0 0 1 7 (-98661343337404) false).map Grid.toRows)
private def box27686_25_gram510_left : Option (Grid 12) := box27686_25_gram510_leftRows.map Grid.ofRows
private theorem box27686_25_gram510_left_eq : splitChild? row27686Orientation.signs box27686_25_gram510_run0 0 0 1 7 (-98661343337404) false = box27686_25_gram510_left := by decide +kernel

private def box27686_25_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram510_run0 0 0 1 7 (-98661343337404) true).map Grid.toRows)
private def box27686_25_gram510_right : Option (Grid 12) := box27686_25_gram510_rightRows.map Grid.ofRows
private theorem box27686_25_gram510_right_eq : splitChild? row27686Orientation.signs box27686_25_gram510_run0 0 0 1 7 (-98661343337404) true = box27686_25_gram510_right := by decide +kernel

private def box27686_25_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram510_left.bind (run row27686Orientation.signs 26 0x97409083987391738091973198409740914080a38493904380918471a041983184317031403187a39143a471a371437197417341))).map Grid.toRows)
private def box27686_25_gram511_run0 : Option (Grid 12) := box27686_25_gram511_run0Rows.map Grid.ofRows
private theorem box27686_25_gram511_run0_eq : (box27686_25_gram510_left.bind (run row27686Orientation.signs 26 0x97409083987391738091973198409740914080a38493904380918471a041983184317031403187a39143a471a371437197417341)) = box27686_25_gram511_run0 := by decide +kernel

private theorem box27686_25_gram511_run : box27686_25_gram510_left.bind (run row27686Orientation.signs 26 0x97409083987391738091973198409740914080a38493904380918471a041983184317031403187a39143a471a371437197417341) = box27686_25_gram511_run0 :=
  box27686_25_gram511_run0_eq

private def box27686_25_gram511_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram511_run0 0 0 1 10 (148563367051391) false).map Grid.toRows)
private def box27686_25_gram511_left : Option (Grid 12) := box27686_25_gram511_leftRows.map Grid.ofRows
private theorem box27686_25_gram511_left_eq : splitChild? row27686Orientation.signs box27686_25_gram511_run0 0 0 1 10 (148563367051391) false = box27686_25_gram511_left := by decide +kernel

private def box27686_25_gram511_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram511_run0 0 0 1 10 (148563367051391) true).map Grid.toRows)
private def box27686_25_gram511_right : Option (Grid 12) := box27686_25_gram511_rightRows.map Grid.ofRows
private theorem box27686_25_gram511_right_eq : splitChild? row27686Orientation.signs box27686_25_gram511_run0 0 0 1 10 (148563367051391) true = box27686_25_gram511_right := by decide +kernel

private def box27686_25_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram511_left.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_25_gram512_run0 : Option (Grid 12) := box27686_25_gram512_run0Rows.map Grid.ofRows
private theorem box27686_25_gram512_run0_eq : (box27686_25_gram511_left.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_25_gram512_run0 := by decide +kernel

private theorem box27686_25_gram512_run : box27686_25_gram511_left.bind (run row27686Orientation.signs 1 0x75a1) = box27686_25_gram512_run0 :=
  box27686_25_gram512_run0_eq

private def box27686_25_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram512_run0 0 0 1 7 (-108262055238632) false).map Grid.toRows)
private def box27686_25_gram512_left : Option (Grid 12) := box27686_25_gram512_leftRows.map Grid.ofRows
private theorem box27686_25_gram512_left_eq : splitChild? row27686Orientation.signs box27686_25_gram512_run0 0 0 1 7 (-108262055238632) false = box27686_25_gram512_left := by decide +kernel

private def box27686_25_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram512_run0 0 0 1 7 (-108262055238632) true).map Grid.toRows)
private def box27686_25_gram512_right : Option (Grid 12) := box27686_25_gram512_rightRows.map Grid.ofRows
private theorem box27686_25_gram512_right_eq : splitChild? row27686Orientation.signs box27686_25_gram512_run0 0 0 1 7 (-108262055238632) true = box27686_25_gram512_right := by decide +kernel

private def box27686_25_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram512_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270a9409740b398b198b7948793b193987390435371a051a0415041973170315031403197409140b39887a398739143904375a154a1a471a3715371437173417031))).map Grid.toRows)
private def box27686_25_gram513_run0 : Option (Grid 12) := box27686_25_gram513_run0Rows.map Grid.ofRows
private theorem box27686_25_gram513_run0_eq : (box27686_25_gram512_left.bind (run row27686Orientation.signs 32 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270a9409740b398b198b7948793b193987390435371a051a0415041973170315031403197409140b39887a398739143904375a154a1a471a3715371437173417031)) = box27686_25_gram513_run0 := by decide +kernel

private def box27686_25_gram513_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram513_run0.bind (run row27686Orientation.signs 14 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270))).map Grid.toRows)
private def box27686_25_gram513_run32 : Option (Grid 12) := box27686_25_gram513_run32Rows.map Grid.ofRows
private theorem box27686_25_gram513_run32_eq : (box27686_25_gram513_run0.bind (run row27686Orientation.signs 14 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270)) = box27686_25_gram513_run32 := by decide +kernel

private theorem box27686_25_gram513_run : box27686_25_gram512_left.bind (run row27686Orientation.signs 46 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270a9409740b398b198b7948793b193987390435371a051a0415041973170315031403197409140b39887a398739143904375a154a1a471a3715371437173417031) = box27686_25_gram513_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270a9409740b398b198b7948793b193987390435371a051a0415041973170315031403197409140b39887a398739143904375a154a1a471a3715371437173417031 box27686_25_gram513_run0_eq (box27686_25_gram513_run32_eq)

def box27686_25_gram513 : Tree 12 := .close 46 0xb753b732b3a9a9b8b7a8b375b265b7839873b5735273ba81b7813270a9409740b398b198b7948793b193987390435371a051a0415041973170315031403197409140b39887a398739143904375a154a1a471a3715371437173417031
private theorem box27686_25_gram513_checked : box27686_25_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram513_run (by decide +kernel)

private def box27686_25_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram512_right.bind (run row27686Orientation.signs 32 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140b398b19887938493b1939873527391738173a0739043a04170315031403132709740b398b79487a387939873904375a154a1a471a37153714371734197317031))).map Grid.toRows)
private def box27686_25_gram514_run0 : Option (Grid 12) := box27686_25_gram514_run0Rows.map Grid.ofRows
private theorem box27686_25_gram514_run0_eq : (box27686_25_gram512_right.bind (run row27686Orientation.signs 32 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140b398b19887938493b1939873527391738173a0739043a04170315031403132709740b398b79487a387939873904375a154a1a471a37153714371734197317031)) = box27686_25_gram514_run0 := by decide +kernel

private def box27686_25_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram514_run0.bind (run row27686Orientation.signs 32 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140))).map Grid.toRows)
private def box27686_25_gram514_run32 : Option (Grid 12) := box27686_25_gram514_run32Rows.map Grid.ofRows
private theorem box27686_25_gram514_run32_eq : (box27686_25_gram514_run0.bind (run row27686Orientation.signs 32 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140)) = box27686_25_gram514_run32 := by decide +kernel

private def box27686_25_gram514_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram514_run32.bind (run row27686Orientation.signs 8 0x75b3b7937583b753b352b571b79085b9))).map Grid.toRows)
private def box27686_25_gram514_run64 : Option (Grid 12) := box27686_25_gram514_run64Rows.map Grid.ofRows
private theorem box27686_25_gram514_run64_eq : (box27686_25_gram514_run32.bind (run row27686Orientation.signs 8 0x75b3b7937583b753b352b571b79085b9)) = box27686_25_gram514_run64 := by decide +kernel

private theorem box27686_25_gram514_run : box27686_25_gram512_right.bind (run row27686Orientation.signs 72 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140b398b19887938493b1939873527391738173a0739043a04170315031403132709740b398b79487a387939873904375a154a1a471a37153714371734197317031) = box27686_25_gram514_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140b398b19887938493b1939873527391738173a0739043a04170315031403132709740b398b79487a387939873904375a154a1a471a37153714371734197317031 box27686_25_gram514_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140 box27686_25_gram514_run32_eq (box27686_25_gram514_run64_eq))

def box27686_25_gram514 : Tree 12 := .close 72 0x75b3b7937583b753b352b571b79085b9b3a9a9b895b8b7a8b2a8b198b1a5b265b065b08487938493b093b4839873b57395738573a273827352736052ba81b78185718041504197313270a94097409140b398b19887938493b1939873527391738173a0739043a04170315031403132709740b398b79487a387939873904375a154a1a471a37153714371734197317031
private theorem box27686_25_gram514_checked : box27686_25_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram514_run (by decide +kernel)

def box27686_25_gram512 : Tree 12 := .split 1 0x75a1 1 7 (-108262055238632) box27686_25_gram513 box27686_25_gram514
private theorem box27686_25_gram512_checked : box27686_25_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram511_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram512_run box27686_25_gram512_left_eq box27686_25_gram512_right_eq box27686_25_gram513_checked box27686_25_gram514_checked

private def box27686_25_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram511_right.bind (run row27686Orientation.signs 9 0x91409083b39880a398738091a04187a3a371))).map Grid.toRows)
private def box27686_25_gram515_run0 : Option (Grid 12) := box27686_25_gram515_run0Rows.map Grid.ofRows
private theorem box27686_25_gram515_run0_eq : (box27686_25_gram511_right.bind (run row27686Orientation.signs 9 0x91409083b39880a398738091a04187a3a371)) = box27686_25_gram515_run0 := by decide +kernel

private theorem box27686_25_gram515_run : box27686_25_gram511_right.bind (run row27686Orientation.signs 9 0x91409083b39880a398738091a04187a3a371) = box27686_25_gram515_run0 :=
  box27686_25_gram515_run0_eq

private def box27686_25_gram515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram515_run0 0 0 1 7 (-108262055238632) false).map Grid.toRows)
private def box27686_25_gram515_left : Option (Grid 12) := box27686_25_gram515_leftRows.map Grid.ofRows
private theorem box27686_25_gram515_left_eq : splitChild? row27686Orientation.signs box27686_25_gram515_run0 0 0 1 7 (-108262055238632) false = box27686_25_gram515_left := by decide +kernel

private def box27686_25_gram515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram515_run0 0 0 1 7 (-108262055238632) true).map Grid.toRows)
private def box27686_25_gram515_right : Option (Grid 12) := box27686_25_gram515_rightRows.map Grid.ofRows
private theorem box27686_25_gram515_right_eq : splitChild? row27686Orientation.signs box27686_25_gram515_run0 0 0 1 7 (-108262055238632) true = box27686_25_gram515_right := by decide +kernel

private def box27686_25_gram516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram515_left.bind (run row27686Orientation.signs 24 0x85b995b89873b57395738573b781857153719740b398b7948793b193987370314031974087a375a1a371437173417031))).map Grid.toRows)
private def box27686_25_gram516_run0 : Option (Grid 12) := box27686_25_gram516_run0Rows.map Grid.ofRows
private theorem box27686_25_gram516_run0_eq : (box27686_25_gram515_left.bind (run row27686Orientation.signs 24 0x85b995b89873b57395738573b781857153719740b398b7948793b193987370314031974087a375a1a371437173417031)) = box27686_25_gram516_run0 := by decide +kernel

private theorem box27686_25_gram516_run : box27686_25_gram515_left.bind (run row27686Orientation.signs 24 0x85b995b89873b57395738573b781857153719740b398b7948793b193987370314031974087a375a1a371437173417031) = box27686_25_gram516_run0 :=
  box27686_25_gram516_run0_eq

def box27686_25_gram516 : Tree 12 := .close 24 0x85b995b89873b57395738573b781857153719740b398b7948793b193987370314031974087a375a1a371437173417031
private theorem box27686_25_gram516_checked : box27686_25_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram515_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram516_run (by decide +kernel)

private def box27686_25_gram517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram515_right.bind (run row27686Orientation.signs 26 0x758385b995b89873b573957385738571537187419740b3a8b398b79487a381a38493b783987387a175a1a3714371734197317031))).map Grid.toRows)
private def box27686_25_gram517_run0 : Option (Grid 12) := box27686_25_gram517_run0Rows.map Grid.ofRows
private theorem box27686_25_gram517_run0_eq : (box27686_25_gram515_right.bind (run row27686Orientation.signs 26 0x758385b995b89873b573957385738571537187419740b3a8b398b79487a381a38493b783987387a175a1a3714371734197317031)) = box27686_25_gram517_run0 := by decide +kernel

private theorem box27686_25_gram517_run : box27686_25_gram515_right.bind (run row27686Orientation.signs 26 0x758385b995b89873b573957385738571537187419740b3a8b398b79487a381a38493b783987387a175a1a3714371734197317031) = box27686_25_gram517_run0 :=
  box27686_25_gram517_run0_eq

def box27686_25_gram517 : Tree 12 := .close 26 0x758385b995b89873b573957385738571537187419740b3a8b398b79487a381a38493b783987387a175a1a3714371734197317031
private theorem box27686_25_gram517_checked : box27686_25_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram515_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram517_run (by decide +kernel)

def box27686_25_gram515 : Tree 12 := .split 9 0x91409083b39880a398738091a04187a3a371 1 7 (-108262055238632) box27686_25_gram516 box27686_25_gram517
private theorem box27686_25_gram515_checked : box27686_25_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram511_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram515_run box27686_25_gram515_left_eq box27686_25_gram515_right_eq box27686_25_gram516_checked box27686_25_gram517_checked

def box27686_25_gram511 : Tree 12 := .split 26 0x97409083987391738091973198409740914080a38493904380918471a041983184317031403187a39143a471a371437197417341 1 10 (148563367051391) box27686_25_gram512 box27686_25_gram515
private theorem box27686_25_gram511_checked : box27686_25_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram510_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram511_run box27686_25_gram511_left_eq box27686_25_gram511_right_eq box27686_25_gram512_checked box27686_25_gram515_checked

private def box27686_25_gram518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram510_right.bind (run row27686Orientation.signs 19 0x849350313270984080a38493a073807353719831a03170314031914387a175a1a37143717341))).map Grid.toRows)
private def box27686_25_gram518_run0 : Option (Grid 12) := box27686_25_gram518_run0Rows.map Grid.ofRows
private theorem box27686_25_gram518_run0_eq : (box27686_25_gram510_right.bind (run row27686Orientation.signs 19 0x849350313270984080a38493a073807353719831a03170314031914387a175a1a37143717341)) = box27686_25_gram518_run0 := by decide +kernel

private theorem box27686_25_gram518_run : box27686_25_gram510_right.bind (run row27686Orientation.signs 19 0x849350313270984080a38493a073807353719831a03170314031914387a175a1a37143717341) = box27686_25_gram518_run0 :=
  box27686_25_gram518_run0_eq

private def box27686_25_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram518_run0 0 0 1 10 (148563367051391) false).map Grid.toRows)
private def box27686_25_gram518_left : Option (Grid 12) := box27686_25_gram518_leftRows.map Grid.ofRows
private theorem box27686_25_gram518_left_eq : splitChild? row27686Orientation.signs box27686_25_gram518_run0 0 0 1 10 (148563367051391) false = box27686_25_gram518_left := by decide +kernel

private def box27686_25_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram518_run0 0 0 1 10 (148563367051391) true).map Grid.toRows)
private def box27686_25_gram518_right : Option (Grid 12) := box27686_25_gram518_rightRows.map Grid.ofRows
private theorem box27686_25_gram518_right_eq : splitChild? row27686Orientation.signs box27686_25_gram518_run0 0 0 1 10 (148563367051391) true = box27686_25_gram518_right := by decide +kernel

private def box27686_25_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram518_left.bind (run row27686Orientation.signs 11 0x527332a0a27332a0984080a3a273807387a175a1a031))).map Grid.toRows)
private def box27686_25_gram519_run0 : Option (Grid 12) := box27686_25_gram519_run0Rows.map Grid.ofRows
private theorem box27686_25_gram519_run0_eq : (box27686_25_gram518_left.bind (run row27686Orientation.signs 11 0x527332a0a27332a0984080a3a273807387a175a1a031)) = box27686_25_gram519_run0 := by decide +kernel

private theorem box27686_25_gram519_run : box27686_25_gram518_left.bind (run row27686Orientation.signs 11 0x527332a0a27332a0984080a3a273807387a175a1a031) = box27686_25_gram519_run0 :=
  box27686_25_gram519_run0_eq

private def box27686_25_gram519_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram519_run0 0 0 1 7 (-89060631436176) false).map Grid.toRows)
private def box27686_25_gram519_left : Option (Grid 12) := box27686_25_gram519_leftRows.map Grid.ofRows
private theorem box27686_25_gram519_left_eq : splitChild? row27686Orientation.signs box27686_25_gram519_run0 0 0 1 7 (-89060631436176) false = box27686_25_gram519_left := by decide +kernel

private def box27686_25_gram519_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram519_run0 0 0 1 7 (-89060631436176) true).map Grid.toRows)
private def box27686_25_gram519_right : Option (Grid 12) := box27686_25_gram519_rightRows.map Grid.ofRows
private theorem box27686_25_gram519_right_eq : splitChild? row27686Orientation.signs box27686_25_gram519_run0 0 0 1 7 (-89060631436176) true = box27686_25_gram519_right := by decide +kernel

private def box27686_25_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram519_left.bind (run row27686Orientation.signs 32 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b39861a5b794b7839873a2735273a073a653904363526052a041973170314031327097406320321087a3527321739143605275a1a471a37153714371974173417031))).map Grid.toRows)
private def box27686_25_gram520_run0 : Option (Grid 12) := box27686_25_gram520_run0Rows.map Grid.ofRows
private theorem box27686_25_gram520_run0_eq : (box27686_25_gram519_left.bind (run row27686Orientation.signs 32 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b39861a5b794b7839873a2735273a073a653904363526052a041973170314031327097406320321087a3527321739143605275a1a471a37153714371974173417031)) = box27686_25_gram520_run0 := by decide +kernel

private def box27686_25_gram520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram520_run0.bind (run row27686Orientation.signs 26 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b398))).map Grid.toRows)
private def box27686_25_gram520_run32 : Option (Grid 12) := box27686_25_gram520_run32Rows.map Grid.ofRows
private theorem box27686_25_gram520_run32_eq : (box27686_25_gram520_run0.bind (run row27686Orientation.signs 26 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b398)) = box27686_25_gram520_run32 := by decide +kernel

private theorem box27686_25_gram520_run : box27686_25_gram519_left.bind (run row27686Orientation.signs 58 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b39861a5b794b7839873a2735273a073a653904363526052a041973170314031327097406320321087a3527321739143605275a1a471a37153714371974173417031) = box27686_25_gram520_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b39861a5b794b7839873a2735273a073a653904363526052a041973170314031327097406320321087a3527321739143605275a1a471a37153714371974173417031 box27686_25_gram520_run0_eq (box27686_25_gram520_run32_eq)

def box27686_25_gram520 : Tree 12 := .close 58 0x926592a35273a95395629652962132a09140961095b661a592a3b5739573a273927352732173a653635232a0a94097409610b39861a5b794b7839873a2735273a073a653904363526052a041973170314031327097406320321087a3527321739143605275a1a471a37153714371974173417031
private theorem box27686_25_gram520_checked : box27686_25_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram519_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram520_run (by decide +kernel)

private def box27686_25_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram519_right.bind (run row27686Orientation.signs 32 0x92659574527397539562965295719731962132a0974091402130961061a592a390a3a273927352732173a073a6536352605254717031403132a0a9406320a2735273a07391439043605275a1a471a37153714371974173417031))).map Grid.toRows)
private def box27686_25_gram521_run0 : Option (Grid 12) := box27686_25_gram521_run0Rows.map Grid.ofRows
private theorem box27686_25_gram521_run0_eq : (box27686_25_gram519_right.bind (run row27686Orientation.signs 32 0x92659574527397539562965295719731962132a0974091402130961061a592a390a3a273927352732173a073a6536352605254717031403132a0a9406320a2735273a07391439043605275a1a471a37153714371974173417031)) = box27686_25_gram521_run0 := by decide +kernel

private def box27686_25_gram521_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram521_run0.bind (run row27686Orientation.signs 13 0x92659574527397539562965295719731962132a0974091402130))).map Grid.toRows)
private def box27686_25_gram521_run32 : Option (Grid 12) := box27686_25_gram521_run32Rows.map Grid.ofRows
private theorem box27686_25_gram521_run32_eq : (box27686_25_gram521_run0.bind (run row27686Orientation.signs 13 0x92659574527397539562965295719731962132a0974091402130)) = box27686_25_gram521_run32 := by decide +kernel

private theorem box27686_25_gram521_run : box27686_25_gram519_right.bind (run row27686Orientation.signs 45 0x92659574527397539562965295719731962132a0974091402130961061a592a390a3a273927352732173a073a6536352605254717031403132a0a9406320a2735273a07391439043605275a1a471a37153714371974173417031) = box27686_25_gram521_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x92659574527397539562965295719731962132a0974091402130961061a592a390a3a273927352732173a073a6536352605254717031403132a0a9406320a2735273a07391439043605275a1a471a37153714371974173417031 box27686_25_gram521_run0_eq (box27686_25_gram521_run32_eq)

def box27686_25_gram521 : Tree 12 := .close 45 0x92659574527397539562965295719731962132a0974091402130961061a592a390a3a273927352732173a073a6536352605254717031403132a0a9406320a2735273a07391439043605275a1a471a37153714371974173417031
private theorem box27686_25_gram521_checked : box27686_25_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram519_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram521_run (by decide +kernel)

def box27686_25_gram519 : Tree 12 := .split 11 0x527332a0a27332a0984080a3a273807387a175a1a031 1 7 (-89060631436176) box27686_25_gram520 box27686_25_gram521
private theorem box27686_25_gram519_checked : box27686_25_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram518_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram519_run box27686_25_gram519_left_eq box27686_25_gram519_right_eq box27686_25_gram520_checked box27686_25_gram521_checked

private def box27686_25_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram518_right.bind (run row27686Orientation.signs 32 0x9562965295719731962196a092a0a9409740a67590a3a273927352732173a073a9439143605275a1a471a3715371437173419731a031703132a0a94061a571a3a983a273527375a173a1a371a031))).map Grid.toRows)
private def box27686_25_gram522_run0 : Option (Grid 12) := box27686_25_gram522_run0Rows.map Grid.ofRows
private theorem box27686_25_gram522_run0_eq : (box27686_25_gram518_right.bind (run row27686Orientation.signs 32 0x9562965295719731962196a092a0a9409740a67590a3a273927352732173a073a9439143605275a1a471a3715371437173419731a031703132a0a94061a571a3a983a273527375a173a1a371a031)) = box27686_25_gram522_run0 := by decide +kernel

private def box27686_25_gram522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram522_run0.bind (run row27686Orientation.signs 7 0x9562965295719731962196a092a0))).map Grid.toRows)
private def box27686_25_gram522_run32 : Option (Grid 12) := box27686_25_gram522_run32Rows.map Grid.ofRows
private theorem box27686_25_gram522_run32_eq : (box27686_25_gram522_run0.bind (run row27686Orientation.signs 7 0x9562965295719731962196a092a0)) = box27686_25_gram522_run32 := by decide +kernel

private theorem box27686_25_gram522_run : box27686_25_gram518_right.bind (run row27686Orientation.signs 39 0x9562965295719731962196a092a0a9409740a67590a3a273927352732173a073a9439143605275a1a471a3715371437173419731a031703132a0a94061a571a3a983a273527375a173a1a371a031) = box27686_25_gram522_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x9562965295719731962196a092a0a9409740a67590a3a273927352732173a073a9439143605275a1a471a3715371437173419731a031703132a0a94061a571a3a983a273527375a173a1a371a031 box27686_25_gram522_run0_eq (box27686_25_gram522_run32_eq)

def box27686_25_gram522 : Tree 12 := .close 39 0x9562965295719731962196a092a0a9409740a67590a3a273927352732173a073a9439143605275a1a471a3715371437173419731a031703132a0a94061a571a3a983a273527375a173a1a371a031
private theorem box27686_25_gram522_checked : box27686_25_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram522_run (by decide +kernel)

def box27686_25_gram518 : Tree 12 := .split 19 0x849350313270984080a38493a073807353719831a03170314031914387a175a1a37143717341 1 10 (148563367051391) box27686_25_gram519 box27686_25_gram522
private theorem box27686_25_gram518_checked : box27686_25_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram510_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram518_run box27686_25_gram518_left_eq box27686_25_gram518_right_eq box27686_25_gram519_checked box27686_25_gram522_checked

def box27686_25_gram510 : Tree 12 := .split 1 0x87a1 1 7 (-98661343337404) box27686_25_gram511 box27686_25_gram518
theorem box27686_25_gram510_checked : box27686_25_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram494_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram510_run box27686_25_gram510_left_eq box27686_25_gram510_right_eq box27686_25_gram511_checked box27686_25_gram518_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
