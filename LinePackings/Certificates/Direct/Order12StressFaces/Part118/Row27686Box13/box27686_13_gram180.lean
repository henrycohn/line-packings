module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931))).map Grid.toRows)
private def box27686_13_gram180_run0 : Option (Grid 12) := box27686_13_gram180_run0Rows.map Grid.ofRows
private theorem box27686_13_gram180_run0_eq : (box27686_13_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931)) = box27686_13_gram180_run0 := by decide +kernel

private theorem box27686_13_gram180_run : box27686_13_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931) = box27686_13_gram180_run0 :=
  box27686_13_gram180_run0_eq

private def box27686_13_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram180_run0 0 0 1 7 (-159931728949548) false).map Grid.toRows)
private def box27686_13_gram180_left : Option (Grid 12) := box27686_13_gram180_leftRows.map Grid.ofRows
private theorem box27686_13_gram180_left_eq : splitChild? row27686Orientation.signs box27686_13_gram180_run0 0 0 1 7 (-159931728949548) false = box27686_13_gram180_left := by decide +kernel

private def box27686_13_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram180_run0 0 0 1 7 (-159931728949548) true).map Grid.toRows)
private def box27686_13_gram180_right : Option (Grid 12) := box27686_13_gram180_rightRows.map Grid.ofRows
private theorem box27686_13_gram180_right_eq : splitChild? row27686Orientation.signs box27686_13_gram180_run0 0 0 1 7 (-159931728949548) true = box27686_13_gram180_right := by decide +kernel

private def box27686_13_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram180_left.bind (run row27686Orientation.signs 32 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793a97398739573974070319870974071302130321080a3a0739073507370314031a9409740713021303210a4754375957487a32173a07354713271735170417531))).map Grid.toRows)
private def box27686_13_gram181_run0 : Option (Grid 12) := box27686_13_gram181_run0Rows.map Grid.ofRows
private theorem box27686_13_gram181_run0_eq : (box27686_13_gram180_left.bind (run row27686Orientation.signs 32 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793a97398739573974070319870974071302130321080a3a0739073507370314031a9409740713021303210a4754375957487a32173a07354713271735170417531)) = box27686_13_gram181_run0 := by decide +kernel

private def box27686_13_gram181_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram181_run0.bind (run row27686Orientation.signs 27 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793))).map Grid.toRows)
private def box27686_13_gram181_run32 : Option (Grid 12) := box27686_13_gram181_run32Rows.map Grid.ofRows
private theorem box27686_13_gram181_run32_eq : (box27686_13_gram181_run0.bind (run row27686Orientation.signs 27 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793)) = box27686_13_gram181_run32 := by decide +kernel

private theorem box27686_13_gram181_run : box27686_13_gram180_left.bind (run row27686Orientation.signs 59 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793a97398739573974070319870974071302130321080a3a0739073507370314031a9409740713021303210a4754375957487a32173a07354713271735170417531) = box27686_13_gram181_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793a97398739573974070319870974071302130321080a3a0739073507370314031a9409740713021303210a4754375957487a32173a07354713271735170417531 box27686_13_gram181_run0_eq (box27686_13_gram181_run32_eq)

private def box27686_13_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram181_run32 0 0 1 10 (182551974320439) false).map Grid.toRows)
private def box27686_13_gram181_left : Option (Grid 12) := box27686_13_gram181_leftRows.map Grid.ofRows
private theorem box27686_13_gram181_left_eq : splitChild? row27686Orientation.signs box27686_13_gram181_run32 0 0 1 10 (182551974320439) false = box27686_13_gram181_left := by decide +kernel

private def box27686_13_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram181_run32 0 0 1 10 (182551974320439) true).map Grid.toRows)
private def box27686_13_gram181_right : Option (Grid 12) := box27686_13_gram181_rightRows.map Grid.ofRows
private theorem box27686_13_gram181_right_eq : splitChild? row27686Orientation.signs box27686_13_gram181_run32 0 0 1 10 (182551974320439) true = box27686_13_gram181_right := by decide +kernel

private def box27686_13_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram181_left.bind (run row27686Orientation.signs 32 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a3879398739673957385737351a9709740632085b9b59885a795b687a375a3879398739673b57395738573907376537351a34163216021a470b7a861a587a375a3ba81a451a051a341))).map Grid.toRows)
private def box27686_13_gram182_run0 : Option (Grid 12) := box27686_13_gram182_run0Rows.map Grid.ofRows
private theorem box27686_13_gram182_run0_eq : (box27686_13_gram181_left.bind (run row27686Orientation.signs 32 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a3879398739673957385737351a9709740632085b9b59885a795b687a375a3879398739673b57395738573907376537351a34163216021a470b7a861a587a375a3ba81a451a051a341)) = box27686_13_gram182_run0 := by decide +kernel

private def box27686_13_gram182_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram182_run0.bind (run row27686Orientation.signs 17 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a38793987396739573))).map Grid.toRows)
private def box27686_13_gram182_run32 : Option (Grid 12) := box27686_13_gram182_run32Rows.map Grid.ofRows
private theorem box27686_13_gram182_run32_eq : (box27686_13_gram182_run0.bind (run row27686Orientation.signs 17 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a38793987396739573)) = box27686_13_gram182_run32 := by decide +kernel

private theorem box27686_13_gram182_run : box27686_13_gram181_left.bind (run row27686Orientation.signs 49 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a3879398739673957385737351a9709740632085b9b59885a795b687a375a3879398739673b57395738573907376537351a34163216021a470b7a861a587a375a3ba81a451a051a341) = box27686_13_gram182_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a3879398739673957385737351a9709740632085b9b59885a795b687a375a3879398739673b57395738573907376537351a34163216021a470b7a861a587a375a3ba81a451a051a341 box27686_13_gram182_run0_eq (box27686_13_gram182_run32_eq)

def box27686_13_gram182 : Tree 12 := .close 49 0x97b5b795b783b573b753b3a9a9b8b7a8b598539795b6ba8587a3879398739673957385737351a9709740632085b9b59885a795b687a375a3879398739673b57395738573907376537351a34163216021a470b7a861a587a375a3ba81a451a051a341
private theorem box27686_13_gram182_checked : box27686_13_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram181_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram182_run (by decide +kernel)

private def box27686_13_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram181_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram183_run0 : Option (Grid 12) := box27686_13_gram183_run0Rows.map Grid.ofRows
private theorem box27686_13_gram183_run0_eq : (box27686_13_gram181_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram183_run0 := by decide +kernel

private theorem box27686_13_gram183_run : box27686_13_gram181_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram183_run0 :=
  box27686_13_gram183_run0_eq

def box27686_13_gram183 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram183_checked : box27686_13_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram181_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram183_run (by decide +kernel)

def box27686_13_gram181 : Tree 12 := .split 59 0xb193632091a560212130321095b69673b5737653213063203210a175b783a451703163216021713021303210b7a8b39861a5a1758793a97398739573974070319870974071302130321080a3a0739073507370314031a9409740713021303210a4754375957487a32173a07354713271735170417531 1 10 (182551974320439) box27686_13_gram182 box27686_13_gram183
private theorem box27686_13_gram181_checked : box27686_13_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram180_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram181_run box27686_13_gram181_left_eq box27686_13_gram181_right_eq box27686_13_gram182_checked box27686_13_gram183_checked

private def box27686_13_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram180_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_13_gram184_run0 : Option (Grid 12) := box27686_13_gram184_run0Rows.map Grid.ofRows
private theorem box27686_13_gram184_run0_eq : (box27686_13_gram180_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_13_gram184_run0 := by decide +kernel

private theorem box27686_13_gram184_run : box27686_13_gram180_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_13_gram184_run0 :=
  box27686_13_gram184_run0_eq

private def box27686_13_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram184_run0 0 0 3 7 (-9263717389197) false).map Grid.toRows)
private def box27686_13_gram184_left : Option (Grid 12) := box27686_13_gram184_leftRows.map Grid.ofRows
private theorem box27686_13_gram184_left_eq : splitChild? row27686Orientation.signs box27686_13_gram184_run0 0 0 3 7 (-9263717389197) false = box27686_13_gram184_left := by decide +kernel

private def box27686_13_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram184_run0 0 0 3 7 (-9263717389197) true).map Grid.toRows)
private def box27686_13_gram184_right : Option (Grid 12) := box27686_13_gram184_rightRows.map Grid.ofRows
private theorem box27686_13_gram184_right_eq : splitChild? row27686Orientation.signs box27686_13_gram184_run0 0 0 3 7 (-9263717389197) true = box27686_13_gram184_right := by decide +kernel

private def box27686_13_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram184_left.bind (run row27686Orientation.signs 3 0x403191434371))).map Grid.toRows)
private def box27686_13_gram185_run0 : Option (Grid 12) := box27686_13_gram185_run0Rows.map Grid.ofRows
private theorem box27686_13_gram185_run0_eq : (box27686_13_gram184_left.bind (run row27686Orientation.signs 3 0x403191434371)) = box27686_13_gram185_run0 := by decide +kernel

private theorem box27686_13_gram185_run : box27686_13_gram184_left.bind (run row27686Orientation.signs 3 0x403191434371) = box27686_13_gram185_run0 :=
  box27686_13_gram185_run0_eq

private def box27686_13_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram185_run0 0 0 1 10 (183152831718295) false).map Grid.toRows)
private def box27686_13_gram185_left : Option (Grid 12) := box27686_13_gram185_leftRows.map Grid.ofRows
private theorem box27686_13_gram185_left_eq : splitChild? row27686Orientation.signs box27686_13_gram185_run0 0 0 1 10 (183152831718295) false = box27686_13_gram185_left := by decide +kernel

private def box27686_13_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram185_run0 0 0 1 10 (183152831718295) true).map Grid.toRows)
private def box27686_13_gram185_right : Option (Grid 12) := box27686_13_gram185_rightRows.map Grid.ofRows
private theorem box27686_13_gram185_right_eq : splitChild? row27686Orientation.signs box27686_13_gram185_run0 0 0 1 10 (183152831718295) true = box27686_13_gram185_right := by decide +kernel

private def box27686_13_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031))).map Grid.toRows)
private def box27686_13_gram186_run0 : Option (Grid 12) := box27686_13_gram186_run0Rows.map Grid.ofRows
private theorem box27686_13_gram186_run0_eq : (box27686_13_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031)) = box27686_13_gram186_run0 := by decide +kernel

private theorem box27686_13_gram186_run : box27686_13_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031) = box27686_13_gram186_run0 :=
  box27686_13_gram186_run0_eq

private def box27686_13_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram186_run0 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram186_left : Option (Grid 12) := box27686_13_gram186_leftRows.map Grid.ofRows
private theorem box27686_13_gram186_left_eq : splitChild? row27686Orientation.signs box27686_13_gram186_run0 0 0 1 7 (-136710626180801) false = box27686_13_gram186_left := by decide +kernel

private def box27686_13_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram186_run0 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram186_right : Option (Grid 12) := box27686_13_gram186_rightRows.map Grid.ofRows
private theorem box27686_13_gram186_right_eq : splitChild? row27686Orientation.signs box27686_13_gram186_run0 0 0 1 7 (-136710626180801) true = box27686_13_gram186_right := by decide +kernel

private def box27686_13_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram186_left.bind (run row27686Orientation.signs 25 0xba81b193b3988793987391739840974084a787a380a3879384939073a341a04140319870a940974075a1a471437197417031))).map Grid.toRows)
private def box27686_13_gram187_run0 : Option (Grid 12) := box27686_13_gram187_run0Rows.map Grid.ofRows
private theorem box27686_13_gram187_run0_eq : (box27686_13_gram186_left.bind (run row27686Orientation.signs 25 0xba81b193b3988793987391739840974084a787a380a3879384939073a341a04140319870a940974075a1a471437197417031)) = box27686_13_gram187_run0 := by decide +kernel

private theorem box27686_13_gram187_run : box27686_13_gram186_left.bind (run row27686Orientation.signs 25 0xba81b193b3988793987391739840974084a787a380a3879384939073a341a04140319870a940974075a1a471437197417031) = box27686_13_gram187_run0 :=
  box27686_13_gram187_run0_eq

private def box27686_13_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram187_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram187_left : Option (Grid 12) := box27686_13_gram187_leftRows.map Grid.ofRows
private theorem box27686_13_gram187_left_eq : splitChild? row27686Orientation.signs box27686_13_gram187_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram187_left := by decide +kernel

private def box27686_13_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram187_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram187_right : Option (Grid 12) := box27686_13_gram187_rightRows.map Grid.ofRows
private theorem box27686_13_gram187_right_eq : splitChild? row27686Orientation.signs box27686_13_gram187_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram187_right := by decide +kernel

private def box27686_13_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173))).map Grid.toRows)
private def box27686_13_gram188_run0 : Option (Grid 12) := box27686_13_gram188_run0Rows.map Grid.ofRows
private theorem box27686_13_gram188_run0_eq : (box27686_13_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173)) = box27686_13_gram188_run0 := by decide +kernel

private theorem box27686_13_gram188_run : box27686_13_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173) = box27686_13_gram188_run0 :=
  box27686_13_gram188_run0_eq

def box27686_13_gram188 : Tree 12 := .close 10 0x73a9a9b8a9739873ba81b19887a3b19398739173
private theorem box27686_13_gram188_checked : box27686_13_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram188_run (by decide +kernel)

private def box27686_13_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram187_right.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793ba81b7a8b398b198b37587a375a38793a983b783a9739873b573ba81a3519740b7a8b39887a38793b193b783987391738173537175317031))).map Grid.toRows)
private def box27686_13_gram189_run0 : Option (Grid 12) := box27686_13_gram189_run0Rows.map Grid.ofRows
private theorem box27686_13_gram189_run0_eq : (box27686_13_gram187_right.bind (run row27686Orientation.signs 32 0xb397b375b7a3ba93b793ba81b7a8b398b198b37587a375a38793a983b783a9739873b573ba81a3519740b7a8b39887a38793b193b783987391738173537175317031)) = box27686_13_gram189_run0 := by decide +kernel

private def box27686_13_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram189_run0.bind (run row27686Orientation.signs 1 0xb397))).map Grid.toRows)
private def box27686_13_gram189_run32 : Option (Grid 12) := box27686_13_gram189_run32Rows.map Grid.ofRows
private theorem box27686_13_gram189_run32_eq : (box27686_13_gram189_run0.bind (run row27686Orientation.signs 1 0xb397)) = box27686_13_gram189_run32 := by decide +kernel

private theorem box27686_13_gram189_run : box27686_13_gram187_right.bind (run row27686Orientation.signs 33 0xb397b375b7a3ba93b793ba81b7a8b398b198b37587a375a38793a983b783a9739873b573ba81a3519740b7a8b39887a38793b193b783987391738173537175317031) = box27686_13_gram189_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb397b375b7a3ba93b793ba81b7a8b398b198b37587a375a38793a983b783a9739873b573ba81a3519740b7a8b39887a38793b193b783987391738173537175317031 box27686_13_gram189_run0_eq (box27686_13_gram189_run32_eq)

def box27686_13_gram189 : Tree 12 := .close 33 0xb397b375b7a3ba93b793ba81b7a8b398b198b37587a375a38793a983b783a9739873b573ba81a3519740b7a8b39887a38793b193b783987391738173537175317031
private theorem box27686_13_gram189_checked : box27686_13_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram189_run (by decide +kernel)

def box27686_13_gram187 : Tree 12 := .split 25 0xba81b193b3988793987391739840974084a787a380a3879384939073a341a04140319870a940974075a1a471437197417031 3 7 (-21243586937877) box27686_13_gram188 box27686_13_gram189
private theorem box27686_13_gram187_checked : box27686_13_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram187_run box27686_13_gram187_left_eq box27686_13_gram187_right_eq box27686_13_gram188_checked box27686_13_gram189_checked

private def box27686_13_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram186_right.bind (run row27686Orientation.signs 16 0x9840847184a7879384939871a3414031a9409740914375a1a471437197417031))).map Grid.toRows)
private def box27686_13_gram190_run0 : Option (Grid 12) := box27686_13_gram190_run0Rows.map Grid.ofRows
private theorem box27686_13_gram190_run0_eq : (box27686_13_gram186_right.bind (run row27686Orientation.signs 16 0x9840847184a7879384939871a3414031a9409740914375a1a471437197417031)) = box27686_13_gram190_run0 := by decide +kernel

private theorem box27686_13_gram190_run : box27686_13_gram186_right.bind (run row27686Orientation.signs 16 0x9840847184a7879384939871a3414031a9409740914375a1a471437197417031) = box27686_13_gram190_run0 :=
  box27686_13_gram190_run0_eq

private def box27686_13_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram190_run0 0 0 3 7 (-21243586937877) false).map Grid.toRows)
private def box27686_13_gram190_left : Option (Grid 12) := box27686_13_gram190_leftRows.map Grid.ofRows
private theorem box27686_13_gram190_left_eq : splitChild? row27686Orientation.signs box27686_13_gram190_run0 0 0 3 7 (-21243586937877) false = box27686_13_gram190_left := by decide +kernel

private def box27686_13_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram190_run0 0 0 3 7 (-21243586937877) true).map Grid.toRows)
private def box27686_13_gram190_right : Option (Grid 12) := box27686_13_gram190_rightRows.map Grid.ofRows
private theorem box27686_13_gram190_right_eq : splitChild? row27686Orientation.signs box27686_13_gram190_run0 0 0 3 7 (-21243586937877) true = box27686_13_gram190_right := by decide +kernel

private def box27686_13_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram190_left.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8b375b793b573ba81b7a8b398b198b375b193ba83b783a9739873b5739740b398b7948793b78397839083987380914031974087a375a387939173a37143717031))).map Grid.toRows)
private def box27686_13_gram191_run0 : Option (Grid 12) := box27686_13_gram191_run0Rows.map Grid.ofRows
private theorem box27686_13_gram191_run0_eq : (box27686_13_gram190_left.bind (run row27686Orientation.signs 32 0xb973b753b3a9a9b8b7a8b375b793b573ba81b7a8b398b198b375b193ba83b783a9739873b5739740b398b7948793b78397839083987380914031974087a375a387939173a37143717031)) = box27686_13_gram191_run0 := by decide +kernel

private def box27686_13_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram191_run0.bind (run row27686Orientation.signs 5 0xb973b753b3a9a9b8b7a8))).map Grid.toRows)
private def box27686_13_gram191_run32 : Option (Grid 12) := box27686_13_gram191_run32Rows.map Grid.ofRows
private theorem box27686_13_gram191_run32_eq : (box27686_13_gram191_run0.bind (run row27686Orientation.signs 5 0xb973b753b3a9a9b8b7a8)) = box27686_13_gram191_run32 := by decide +kernel

private theorem box27686_13_gram191_run : box27686_13_gram190_left.bind (run row27686Orientation.signs 37 0xb973b753b3a9a9b8b7a8b375b793b573ba81b7a8b398b198b375b193ba83b783a9739873b5739740b398b7948793b78397839083987380914031974087a375a387939173a37143717031) = box27686_13_gram191_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb973b753b3a9a9b8b7a8b375b793b573ba81b7a8b398b198b375b193ba83b783a9739873b5739740b398b7948793b78397839083987380914031974087a375a387939173a37143717031 box27686_13_gram191_run0_eq (box27686_13_gram191_run32_eq)

def box27686_13_gram191 : Tree 12 := .close 37 0xb973b753b3a9a9b8b7a8b375b793b573ba81b7a8b398b198b375b193ba83b783a9739873b5739740b398b7948793b78397839083987380914031974087a375a387939173a37143717031
private theorem box27686_13_gram191_checked : box27686_13_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram191_run (by decide +kernel)

private def box27686_13_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram190_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783b573b3a9a9b8b7a8b3758793a9739873b5739073ba81b7819740b7a8b198b19398739173817390739740b398879397839873527390733270974087a390737031))).map Grid.toRows)
private def box27686_13_gram192_run0 : Option (Grid 12) := box27686_13_gram192_run0Rows.map Grid.ofRows
private theorem box27686_13_gram192_run0_eq : (box27686_13_gram190_right.bind (run row27686Orientation.signs 32 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783b573b3a9a9b8b7a8b3758793a9739873b5739073ba81b7819740b7a8b198b19398739173817390739740b398879397839873527390733270974087a390737031)) = box27686_13_gram192_run0 := by decide +kernel

private def box27686_13_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram192_run0.bind (run row27686Orientation.signs 14 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783))).map Grid.toRows)
private def box27686_13_gram192_run32 : Option (Grid 12) := box27686_13_gram192_run32Rows.map Grid.ofRows
private theorem box27686_13_gram192_run32_eq : (box27686_13_gram192_run0.bind (run row27686Orientation.signs 14 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783)) = box27686_13_gram192_run32 := by decide +kernel

private theorem box27686_13_gram192_run : box27686_13_gram190_right.bind (run row27686Orientation.signs 46 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783b573b3a9a9b8b7a8b3758793a9739873b5739073ba81b7819740b7a8b198b19398739173817390739740b398879397839873527390733270974087a390737031) = box27686_13_gram192_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783b573b3a9a9b8b7a8b3758793a9739873b5739073ba81b7819740b7a8b198b19398739173817390739740b398879397839873527390733270974087a390737031 box27686_13_gram192_run0_eq (box27686_13_gram192_run32_eq)

def box27686_13_gram192 : Tree 12 := .close 46 0xb265b573b2735273b753b7323270b39752b6b375b265709497a3b783b573b3a9a9b8b7a8b3758793a9739873b5739073ba81b7819740b7a8b198b19398739173817390739740b398879397839873527390733270974087a390737031
private theorem box27686_13_gram192_checked : box27686_13_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram192_run (by decide +kernel)

def box27686_13_gram190 : Tree 12 := .split 16 0x9840847184a7879384939871a3414031a9409740914375a1a471437197417031 3 7 (-21243586937877) box27686_13_gram191 box27686_13_gram192
private theorem box27686_13_gram190_checked : box27686_13_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram190_run box27686_13_gram190_left_eq box27686_13_gram190_right_eq box27686_13_gram191_checked box27686_13_gram192_checked

def box27686_13_gram186 : Tree 12 := .split 5 0x87a380a3a451a931a031 1 7 (-136710626180801) box27686_13_gram187 box27686_13_gram190
private theorem box27686_13_gram186_checked : box27686_13_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram186_run box27686_13_gram186_left_eq box27686_13_gram186_right_eq box27686_13_gram187_checked box27686_13_gram190_checked

private def box27686_13_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram185_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram193_run0 : Option (Grid 12) := box27686_13_gram193_run0Rows.map Grid.ofRows
private theorem box27686_13_gram193_run0_eq : (box27686_13_gram185_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram193_run0 := by decide +kernel

private theorem box27686_13_gram193_run : box27686_13_gram185_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram193_run0 :=
  box27686_13_gram193_run0_eq

def box27686_13_gram193 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram193_checked : box27686_13_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram193_run (by decide +kernel)

def box27686_13_gram185 : Tree 12 := .split 3 0x403191434371 1 10 (183152831718295) box27686_13_gram186 box27686_13_gram193
private theorem box27686_13_gram185_checked : box27686_13_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram185_run box27686_13_gram185_left_eq box27686_13_gram185_right_eq box27686_13_gram186_checked box27686_13_gram193_checked

private def box27686_13_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram184_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_13_gram194_run0 : Option (Grid 12) := box27686_13_gram194_run0Rows.map Grid.ofRows
private theorem box27686_13_gram194_run0_eq : (box27686_13_gram184_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_13_gram194_run0 := by decide +kernel

private theorem box27686_13_gram194_run : box27686_13_gram184_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_13_gram194_run0 :=
  box27686_13_gram194_run0_eq

private def box27686_13_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram194_run0 0 0 1 10 (183152831718295) false).map Grid.toRows)
private def box27686_13_gram194_left : Option (Grid 12) := box27686_13_gram194_leftRows.map Grid.ofRows
private theorem box27686_13_gram194_left_eq : splitChild? row27686Orientation.signs box27686_13_gram194_run0 0 0 1 10 (183152831718295) false = box27686_13_gram194_left := by decide +kernel

private def box27686_13_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram194_run0 0 0 1 10 (183152831718295) true).map Grid.toRows)
private def box27686_13_gram194_right : Option (Grid 12) := box27686_13_gram194_rightRows.map Grid.ofRows
private theorem box27686_13_gram194_right_eq : splitChild? row27686Orientation.signs box27686_13_gram194_run0 0 0 1 10 (183152831718295) true = box27686_13_gram194_right := by decide +kernel

private def box27686_13_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram194_left.bind (run row27686Orientation.signs 6 0x87a375a39541a341a451a051))).map Grid.toRows)
private def box27686_13_gram195_run0 : Option (Grid 12) := box27686_13_gram195_run0Rows.map Grid.ofRows
private theorem box27686_13_gram195_run0_eq : (box27686_13_gram194_left.bind (run row27686Orientation.signs 6 0x87a375a39541a341a451a051)) = box27686_13_gram195_run0 := by decide +kernel

private theorem box27686_13_gram195_run : box27686_13_gram194_left.bind (run row27686Orientation.signs 6 0x87a375a39541a341a451a051) = box27686_13_gram195_run0 :=
  box27686_13_gram195_run0_eq

private def box27686_13_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram195_run0 0 0 1 7 (-136710626180801) false).map Grid.toRows)
private def box27686_13_gram195_left : Option (Grid 12) := box27686_13_gram195_leftRows.map Grid.ofRows
private theorem box27686_13_gram195_left_eq : splitChild? row27686Orientation.signs box27686_13_gram195_run0 0 0 1 7 (-136710626180801) false = box27686_13_gram195_left := by decide +kernel

private def box27686_13_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram195_run0 0 0 1 7 (-136710626180801) true).map Grid.toRows)
private def box27686_13_gram195_right : Option (Grid 12) := box27686_13_gram195_rightRows.map Grid.ofRows
private theorem box27686_13_gram195_right_eq : splitChild? row27686Orientation.signs box27686_13_gram195_run0 0 0 1 7 (-136710626180801) true = box27686_13_gram195_right := by decide +kernel

private def box27686_13_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram195_left.bind (run row27686Orientation.signs 32 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031503140319740b398437587a3879398735371735140319840974084a7437587a375a3879384939073a35140319870974043758073a47154715371974175317031))).map Grid.toRows)
private def box27686_13_gram196_run0 : Option (Grid 12) := box27686_13_gram196_run0Rows.map Grid.ofRows
private theorem box27686_13_gram196_run0_eq : (box27686_13_gram195_left.bind (run row27686Orientation.signs 32 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031503140319740b398437587a3879398735371735140319840974084a7437587a375a3879384939073a35140319870974043758073a47154715371974175317031)) = box27686_13_gram196_run0 := by decide +kernel

private def box27686_13_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram196_run0.bind (run row27686Orientation.signs 26 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031))).map Grid.toRows)
private def box27686_13_gram196_run32 : Option (Grid 12) := box27686_13_gram196_run32Rows.map Grid.ofRows
private theorem box27686_13_gram196_run32_eq : (box27686_13_gram196_run0.bind (run row27686Orientation.signs 26 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031)) = box27686_13_gram196_run32 := by decide +kernel

private theorem box27686_13_gram196_run : box27686_13_gram195_left.bind (run row27686Orientation.signs 58 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031503140319740b398437587a3879398735371735140319840974084a7437587a375a3879384939073a35140319870974043758073a47154715371974175317031) = box27686_13_gram196_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031503140319740b398437587a3879398735371735140319840974084a7437587a375a3879384939073a35140319870974043758073a47154715371974175317031 box27686_13_gram196_run0_eq (box27686_13_gram196_run32_eq)

def box27686_13_gram196 : Tree 12 := .close 58 0x985385b995b89873857385b995b885a787a387939873b5739573857373519740b7a8b398705487a375a38793b7839873a3517031503140319740b398437587a3879398735371735140319840974084a7437587a375a3879384939073a35140319870974043758073a47154715371974175317031
private theorem box27686_13_gram196_checked : box27686_13_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram196_run (by decide +kernel)

private def box27686_13_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram195_right.bind (run row27686Orientation.signs 10 0x849398a39741a3414031a94087a175a1a4714371))).map Grid.toRows)
private def box27686_13_gram197_run0 : Option (Grid 12) := box27686_13_gram197_run0Rows.map Grid.ofRows
private theorem box27686_13_gram197_run0_eq : (box27686_13_gram195_right.bind (run row27686Orientation.signs 10 0x849398a39741a3414031a94087a175a1a4714371)) = box27686_13_gram197_run0 := by decide +kernel

private theorem box27686_13_gram197_run : box27686_13_gram195_right.bind (run row27686Orientation.signs 10 0x849398a39741a3414031a94087a175a1a4714371) = box27686_13_gram197_run0 :=
  box27686_13_gram197_run0_eq

private def box27686_13_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram197_run0 0 0 3 7 (2716152159483) false).map Grid.toRows)
private def box27686_13_gram197_left : Option (Grid 12) := box27686_13_gram197_leftRows.map Grid.ofRows
private theorem box27686_13_gram197_left_eq : splitChild? row27686Orientation.signs box27686_13_gram197_run0 0 0 3 7 (2716152159483) false = box27686_13_gram197_left := by decide +kernel

private def box27686_13_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram197_run0 0 0 3 7 (2716152159483) true).map Grid.toRows)
private def box27686_13_gram197_right : Option (Grid 12) := box27686_13_gram197_rightRows.map Grid.ofRows
private theorem box27686_13_gram197_right_eq : splitChild? row27686Orientation.signs box27686_13_gram197_run0 0 0 3 7 (2716152159483) true = box27686_13_gram197_right := by decide +kernel

private def box27686_13_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram197_left.bind (run row27686Orientation.signs 19 0xb193b3988793987398409740917390738073847184a7879398714031974087a3914343717031))).map Grid.toRows)
private def box27686_13_gram198_run0 : Option (Grid 12) := box27686_13_gram198_run0Rows.map Grid.ofRows
private theorem box27686_13_gram198_run0_eq : (box27686_13_gram197_left.bind (run row27686Orientation.signs 19 0xb193b3988793987398409740917390738073847184a7879398714031974087a3914343717031)) = box27686_13_gram198_run0 := by decide +kernel

private theorem box27686_13_gram198_run : box27686_13_gram197_left.bind (run row27686Orientation.signs 19 0xb193b3988793987398409740917390738073847184a7879398714031974087a3914343717031) = box27686_13_gram198_run0 :=
  box27686_13_gram198_run0_eq

private def box27686_13_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram198_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram198_left : Option (Grid 12) := box27686_13_gram198_leftRows.map Grid.ofRows
private theorem box27686_13_gram198_left_eq : splitChild? row27686Orientation.signs box27686_13_gram198_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram198_left := by decide +kernel

private def box27686_13_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram198_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram198_right : Option (Grid 12) := box27686_13_gram198_rightRows.map Grid.ofRows
private theorem box27686_13_gram198_right_eq : splitChild? row27686Orientation.signs box27686_13_gram198_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram198_right := by decide +kernel

private def box27686_13_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram198_left.bind (run row27686Orientation.signs 32 0xb753b562b3a9a9b8b7a8ba9852b6b265b2a38793a9739873b573ba81b7819740b7a8b398b19887939873a273527391738173ba81537140313270974087a375a3a98381739073a371437175317031))).map Grid.toRows)
private def box27686_13_gram199_run0 : Option (Grid 12) := box27686_13_gram199_run0Rows.map Grid.ofRows
private theorem box27686_13_gram199_run0_eq : (box27686_13_gram198_left.bind (run row27686Orientation.signs 32 0xb753b562b3a9a9b8b7a8ba9852b6b265b2a38793a9739873b573ba81b7819740b7a8b398b19887939873a273527391738173ba81537140313270974087a375a3a98381739073a371437175317031)) = box27686_13_gram199_run0 := by decide +kernel

private def box27686_13_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram199_run0.bind (run row27686Orientation.signs 7 0xb753b562b3a9a9b8b7a8ba9852b6))).map Grid.toRows)
private def box27686_13_gram199_run32 : Option (Grid 12) := box27686_13_gram199_run32Rows.map Grid.ofRows
private theorem box27686_13_gram199_run32_eq : (box27686_13_gram199_run0.bind (run row27686Orientation.signs 7 0xb753b562b3a9a9b8b7a8ba9852b6)) = box27686_13_gram199_run32 := by decide +kernel

private theorem box27686_13_gram199_run : box27686_13_gram198_left.bind (run row27686Orientation.signs 39 0xb753b562b3a9a9b8b7a8ba9852b6b265b2a38793a9739873b573ba81b7819740b7a8b398b19887939873a273527391738173ba81537140313270974087a375a3a98381739073a371437175317031) = box27686_13_gram199_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xb753b562b3a9a9b8b7a8ba9852b6b265b2a38793a9739873b573ba81b7819740b7a8b398b19887939873a273527391738173ba81537140313270974087a375a3a98381739073a371437175317031 box27686_13_gram199_run0_eq (box27686_13_gram199_run32_eq)

def box27686_13_gram199 : Tree 12 := .close 39 0xb753b562b3a9a9b8b7a8ba9852b6b265b2a38793a9739873b573ba81b7819740b7a8b398b19887939873a273527391738173ba81537140313270974087a375a3a98381739073a371437175317031
private theorem box27686_13_gram199_checked : box27686_13_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram198_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram199_run (by decide +kernel)

private def box27686_13_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram198_right.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b7a8b398b1989873a273917381732173ba813270974087a375a3b1939173a3717031))).map Grid.toRows)
private def box27686_13_gram200_run0 : Option (Grid 12) := box27686_13_gram200_run0Rows.map Grid.ofRows
private theorem box27686_13_gram200_run0_eq : (box27686_13_gram198_right.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b7a8b398b1989873a273917381732173ba813270974087a375a3b1939173a3717031)) = box27686_13_gram200_run0 := by decide +kernel

private theorem box27686_13_gram200_run : box27686_13_gram198_right.bind (run row27686Orientation.signs 24 0xa15252b6b2a3b5735273ba81b781b7a8b398b1989873a273917381732173ba813270974087a375a3b1939173a3717031) = box27686_13_gram200_run0 :=
  box27686_13_gram200_run0_eq

def box27686_13_gram200 : Tree 12 := .close 24 0xa15252b6b2a3b5735273ba81b781b7a8b398b1989873a273917381732173ba813270974087a375a3b1939173a3717031
private theorem box27686_13_gram200_checked : box27686_13_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram200_run (by decide +kernel)

def box27686_13_gram198 : Tree 12 := .split 19 0xb193b3988793987398409740917390738073847184a7879398714031974087a3914343717031 1 7 (-125100074796427) box27686_13_gram199 box27686_13_gram200
private theorem box27686_13_gram198_checked : box27686_13_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram198_run box27686_13_gram198_left_eq box27686_13_gram198_right_eq box27686_13_gram199_checked box27686_13_gram200_checked

private def box27686_13_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram197_right.bind (run row27686Orientation.signs 13 0x9840847184a787a38793a3519840974084a787a3807353717031))).map Grid.toRows)
private def box27686_13_gram201_run0 : Option (Grid 12) := box27686_13_gram201_run0Rows.map Grid.ofRows
private theorem box27686_13_gram201_run0_eq : (box27686_13_gram197_right.bind (run row27686Orientation.signs 13 0x9840847184a787a38793a3519840974084a787a3807353717031)) = box27686_13_gram201_run0 := by decide +kernel

private theorem box27686_13_gram201_run : box27686_13_gram197_right.bind (run row27686Orientation.signs 13 0x9840847184a787a38793a3519840974084a787a3807353717031) = box27686_13_gram201_run0 :=
  box27686_13_gram201_run0_eq

private def box27686_13_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram201_run0 0 0 1 7 (-125100074796427) false).map Grid.toRows)
private def box27686_13_gram201_left : Option (Grid 12) := box27686_13_gram201_leftRows.map Grid.ofRows
private theorem box27686_13_gram201_left_eq : splitChild? row27686Orientation.signs box27686_13_gram201_run0 0 0 1 7 (-125100074796427) false = box27686_13_gram201_left := by decide +kernel

private def box27686_13_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram201_run0 0 0 1 7 (-125100074796427) true).map Grid.toRows)
private def box27686_13_gram201_right : Option (Grid 12) := box27686_13_gram201_rightRows.map Grid.ofRows
private theorem box27686_13_gram201_right_eq : splitChild? row27686Orientation.signs box27686_13_gram201_run0 0 0 1 7 (-125100074796427) true = box27686_13_gram201_right := by decide +kernel

private def box27686_13_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a79873b573957385739740b7a8b39887a375a38793b7839873a351403197405371437175317031))).map Grid.toRows)
private def box27686_13_gram202_run0 : Option (Grid 12) := box27686_13_gram202_run0Rows.map Grid.ofRows
private theorem box27686_13_gram202_run0_eq : (box27686_13_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a79873b573957385739740b7a8b39887a375a38793b7839873a351403197405371437175317031)) = box27686_13_gram202_run0 := by decide +kernel

private theorem box27686_13_gram202_run : box27686_13_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a79873b573957385739740b7a8b39887a375a38793b7839873a351403197405371437175317031) = box27686_13_gram202_run0 :=
  box27686_13_gram202_run0_eq

def box27686_13_gram202 : Tree 12 := .close 22 0x85b995b885a79873b573957385739740b7a8b39887a375a38793b7839873a351403197405371437175317031
private theorem box27686_13_gram202_checked : box27686_13_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram202_run (by decide +kernel)

private def box27686_13_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram201_right.bind (run row27686Orientation.signs 32 0x70527532503152b6b26575a3b2a3b5735273ba81b7815371b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a34140313270974087a387939073a471a37143717031))).map Grid.toRows)
private def box27686_13_gram203_run0 : Option (Grid 12) := box27686_13_gram203_run0Rows.map Grid.ofRows
private theorem box27686_13_gram203_run0_eq : (box27686_13_gram201_right.bind (run row27686Orientation.signs 32 0x70527532503152b6b26575a3b2a3b5735273ba81b7815371b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a34140313270974087a387939073a471a37143717031)) = box27686_13_gram203_run0 := by decide +kernel

private def box27686_13_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram203_run0.bind (run row27686Orientation.signs 7 0x70527532503152b6b26575a3b2a3))).map Grid.toRows)
private def box27686_13_gram203_run32 : Option (Grid 12) := box27686_13_gram203_run32Rows.map Grid.ofRows
private theorem box27686_13_gram203_run32_eq : (box27686_13_gram203_run0.bind (run row27686Orientation.signs 7 0x70527532503152b6b26575a3b2a3)) = box27686_13_gram203_run32 := by decide +kernel

private theorem box27686_13_gram203_run : box27686_13_gram201_right.bind (run row27686Orientation.signs 39 0x70527532503152b6b26575a3b2a3b5735273ba81b7815371b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a34140313270974087a387939073a471a37143717031) = box27686_13_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x70527532503152b6b26575a3b2a3b5735273ba81b7815371b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a34140313270974087a387939073a471a37143717031 box27686_13_gram203_run0_eq (box27686_13_gram203_run32_eq)

def box27686_13_gram203 : Tree 12 := .close 39 0x70527532503152b6b26575a3b2a3b5735273ba81b7815371b7a8b398b1988793b193ba839873917381739740b39887a375a387939873a273a34140313270974087a387939073a471a37143717031
private theorem box27686_13_gram203_checked : box27686_13_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram203_run (by decide +kernel)

def box27686_13_gram201 : Tree 12 := .split 13 0x9840847184a787a38793a3519840974084a787a3807353717031 1 7 (-125100074796427) box27686_13_gram202 box27686_13_gram203
private theorem box27686_13_gram201_checked : box27686_13_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram201_run box27686_13_gram201_left_eq box27686_13_gram201_right_eq box27686_13_gram202_checked box27686_13_gram203_checked

def box27686_13_gram197 : Tree 12 := .split 10 0x849398a39741a3414031a94087a175a1a4714371 3 7 (2716152159483) box27686_13_gram198 box27686_13_gram201
private theorem box27686_13_gram197_checked : box27686_13_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram197_run box27686_13_gram197_left_eq box27686_13_gram197_right_eq box27686_13_gram198_checked box27686_13_gram201_checked

def box27686_13_gram195 : Tree 12 := .split 6 0x87a375a39541a341a451a051 1 7 (-136710626180801) box27686_13_gram196 box27686_13_gram197
private theorem box27686_13_gram195_checked : box27686_13_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram195_run box27686_13_gram195_left_eq box27686_13_gram195_right_eq box27686_13_gram196_checked box27686_13_gram197_checked

private def box27686_13_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram194_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_13_gram204_run0 : Option (Grid 12) := box27686_13_gram204_run0Rows.map Grid.ofRows
private theorem box27686_13_gram204_run0_eq : (box27686_13_gram194_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_13_gram204_run0 := by decide +kernel

private theorem box27686_13_gram204_run : box27686_13_gram194_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_13_gram204_run0 :=
  box27686_13_gram204_run0_eq

def box27686_13_gram204 : Tree 12 := .close 1 0xa031
private theorem box27686_13_gram204_checked : box27686_13_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram204_run (by decide +kernel)

def box27686_13_gram194 : Tree 12 := .split 2 0x50737031 1 10 (183152831718295) box27686_13_gram195 box27686_13_gram204
private theorem box27686_13_gram194_checked : box27686_13_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram194_run box27686_13_gram194_left_eq box27686_13_gram194_right_eq box27686_13_gram195_checked box27686_13_gram204_checked

def box27686_13_gram184 : Tree 12 := .split 2 0x43755471 3 7 (-9263717389197) box27686_13_gram185 box27686_13_gram194
private theorem box27686_13_gram184_checked : box27686_13_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram180_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram184_run box27686_13_gram184_left_eq box27686_13_gram184_right_eq box27686_13_gram185_checked box27686_13_gram194_checked

def box27686_13_gram180 : Tree 12 := .split 4 0x75a3a451a351a931 1 7 (-159931728949548) box27686_13_gram181 box27686_13_gram184
theorem box27686_13_gram180_checked : box27686_13_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram180_run box27686_13_gram180_left_eq box27686_13_gram180_right_eq box27686_13_gram181_checked box27686_13_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
