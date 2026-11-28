module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931))).map Grid.toRows)
private def box27686_14_gram182_run0 : Option (Grid 12) := box27686_14_gram182_run0Rows.map Grid.ofRows
private theorem box27686_14_gram182_run0_eq : (box27686_14_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931)) = box27686_14_gram182_run0 := by decide +kernel

private theorem box27686_14_gram182_run : box27686_14_gram114_right.bind (run row27686Orientation.signs 4 0x75a3a451a351a931) = box27686_14_gram182_run0 :=
  box27686_14_gram182_run0_eq

private def box27686_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram182_run0 0 0 1 7 (-160205639698577) false).map Grid.toRows)
private def box27686_14_gram182_left : Option (Grid 12) := box27686_14_gram182_leftRows.map Grid.ofRows
private theorem box27686_14_gram182_left_eq : splitChild? row27686Orientation.signs box27686_14_gram182_run0 0 0 1 7 (-160205639698577) false = box27686_14_gram182_left := by decide +kernel

private def box27686_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram182_run0 0 0 1 7 (-160205639698577) true).map Grid.toRows)
private def box27686_14_gram182_right : Option (Grid 12) := box27686_14_gram182_rightRows.map Grid.ofRows
private theorem box27686_14_gram182_right_eq : splitChild? row27686Orientation.signs box27686_14_gram182_run0 0 0 1 7 (-160205639698577) true = box27686_14_gram182_right := by decide +kernel

private def box27686_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram182_left.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210b398879398735371703198709740713021303210907370314031a940974071302130321061a5a675a4754375957487a380a32173a07354713271735170417531))).map Grid.toRows)
private def box27686_14_gram183_run0 : Option (Grid 12) := box27686_14_gram183_run0Rows.map Grid.ofRows
private theorem box27686_14_gram183_run0_eq : (box27686_14_gram182_left.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210b398879398735371703198709740713021303210907370314031a940974071302130321061a5a675a4754375957487a380a32173a07354713271735170417531)) = box27686_14_gram183_run0 := by decide +kernel

private def box27686_14_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram183_run0.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210))).map Grid.toRows)
private def box27686_14_gram183_run32 : Option (Grid 12) := box27686_14_gram183_run32Rows.map Grid.ofRows
private theorem box27686_14_gram183_run32_eq : (box27686_14_gram183_run0.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210)) = box27686_14_gram183_run32 := by decide +kernel

private def box27686_14_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram183_run32.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351))).map Grid.toRows)
private def box27686_14_gram183_run64 : Option (Grid 12) := box27686_14_gram183_run64Rows.map Grid.ofRows
private theorem box27686_14_gram183_run64_eq : (box27686_14_gram183_run32.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351)) = box27686_14_gram183_run64 := by decide +kernel

private def box27686_14_gram183_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram183_run64.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793))).map Grid.toRows)
private def box27686_14_gram183_run96 : Option (Grid 12) := box27686_14_gram183_run96Rows.map Grid.ofRows
private theorem box27686_14_gram183_run96_eq : (box27686_14_gram183_run64.bind (run row27686Orientation.signs 32 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793)) = box27686_14_gram183_run96 := by decide +kernel

private def box27686_14_gram183_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram183_run96.bind (run row27686Orientation.signs 3 0xb69596858675))).map Grid.toRows)
private def box27686_14_gram183_run128 : Option (Grid 12) := box27686_14_gram183_run128Rows.map Grid.ofRows
private theorem box27686_14_gram183_run128_eq : (box27686_14_gram183_run96.bind (run row27686Orientation.signs 3 0xb69596858675)) = box27686_14_gram183_run128 := by decide +kernel

private theorem box27686_14_gram183_run : box27686_14_gram182_left.bind (run row27686Orientation.signs 131 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210b398879398735371703198709740713021303210907370314031a940974071302130321061a5a675a4754375957487a380a32173a07354713271735170417531) = box27686_14_gram183_run128 :=
  run_from_eq row27686Orientation.signs 32 99 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210b398879398735371703198709740713021303210907370314031a940974071302130321061a5a675a4754375957487a380a32173a07354713271735170417531 box27686_14_gram183_run0_eq (run_from_eq row27686Orientation.signs 32 67 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210 box27686_14_gram183_run32_eq (run_from_eq row27686Orientation.signs 32 35 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351 box27686_14_gram183_run64_eq (run_from_eq row27686Orientation.signs 32 3 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793 box27686_14_gram183_run96_eq (box27686_14_gram183_run128_eq))))

def box27686_14_gram183 : Tree 12 := .close 131 0xb6959685867576b375b375a38793b7839873b573957385739853b753b781a3517351974071306320321085b975a9b3a9a9b8b7a8b198539795b691a5ba85a17587a375a38793b193a97398739673957385739173a351735170319740713021306320321085b9b598b39885a795b691a587a375a3879398739673b5739573857376535371a351735170314031632160219740713021306320321095b8b7a8b39885a761a54375a17587a375a38793b783a973987385735371a351703160219740713021303210b398879398735371703198709740713021303210907370314031a940974071302130321061a5a675a4754375957487a380a32173a07354713271735170417531
private theorem box27686_14_gram183_checked : box27686_14_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram182_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram183_run (by decide +kernel)

private def box27686_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram182_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_14_gram184_run0 : Option (Grid 12) := box27686_14_gram184_run0Rows.map Grid.ofRows
private theorem box27686_14_gram184_run0_eq : (box27686_14_gram182_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_14_gram184_run0 := by decide +kernel

private theorem box27686_14_gram184_run : box27686_14_gram182_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_14_gram184_run0 :=
  box27686_14_gram184_run0_eq

private def box27686_14_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram184_run0 0 0 3 7 (-8825760515265) false).map Grid.toRows)
private def box27686_14_gram184_left : Option (Grid 12) := box27686_14_gram184_leftRows.map Grid.ofRows
private theorem box27686_14_gram184_left_eq : splitChild? row27686Orientation.signs box27686_14_gram184_run0 0 0 3 7 (-8825760515265) false = box27686_14_gram184_left := by decide +kernel

private def box27686_14_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram184_run0 0 0 3 7 (-8825760515265) true).map Grid.toRows)
private def box27686_14_gram184_right : Option (Grid 12) := box27686_14_gram184_rightRows.map Grid.ofRows
private theorem box27686_14_gram184_right_eq : splitChild? row27686Orientation.signs box27686_14_gram184_run0 0 0 3 7 (-8825760515265) true = box27686_14_gram184_right := by decide +kernel

private theorem box27686_14_gram185_run : box27686_14_gram184_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram184_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram184_left

private def box27686_14_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram184_left 0 0 1 10 (183382146069542) false).map Grid.toRows)
private def box27686_14_gram185_left : Option (Grid 12) := box27686_14_gram185_leftRows.map Grid.ofRows
private theorem box27686_14_gram185_left_eq : splitChild? row27686Orientation.signs box27686_14_gram184_left 0 0 1 10 (183382146069542) false = box27686_14_gram185_left := by decide +kernel

private def box27686_14_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram184_left 0 0 1 10 (183382146069542) true).map Grid.toRows)
private def box27686_14_gram185_right : Option (Grid 12) := box27686_14_gram185_rightRows.map Grid.ofRows
private theorem box27686_14_gram185_right_eq : splitChild? row27686Orientation.signs box27686_14_gram184_left 0 0 1 10 (183382146069542) true = box27686_14_gram185_right := by decide +kernel

private def box27686_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031))).map Grid.toRows)
private def box27686_14_gram186_run0 : Option (Grid 12) := box27686_14_gram186_run0Rows.map Grid.ofRows
private theorem box27686_14_gram186_run0_eq : (box27686_14_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031)) = box27686_14_gram186_run0 := by decide +kernel

private theorem box27686_14_gram186_run : box27686_14_gram185_left.bind (run row27686Orientation.signs 5 0x87a380a3a451a931a031) = box27686_14_gram186_run0 :=
  box27686_14_gram186_run0_eq

private def box27686_14_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram186_run0 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram186_left : Option (Grid 12) := box27686_14_gram186_leftRows.map Grid.ofRows
private theorem box27686_14_gram186_left_eq : splitChild? row27686Orientation.signs box27686_14_gram186_run0 0 0 1 7 (-137029133327611) false = box27686_14_gram186_left := by decide +kernel

private def box27686_14_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram186_run0 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram186_right : Option (Grid 12) := box27686_14_gram186_rightRows.map Grid.ofRows
private theorem box27686_14_gram186_right_eq : splitChild? row27686Orientation.signs box27686_14_gram186_run0 0 0 1 7 (-137029133327611) true = box27686_14_gram186_right := by decide +kernel

private def box27686_14_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram186_left.bind (run row27686Orientation.signs 24 0xba81b193b3989873917397409840914084a787a380a3879384939073a341a04140319870a9409740a471437197417031))).map Grid.toRows)
private def box27686_14_gram187_run0 : Option (Grid 12) := box27686_14_gram187_run0Rows.map Grid.ofRows
private theorem box27686_14_gram187_run0_eq : (box27686_14_gram186_left.bind (run row27686Orientation.signs 24 0xba81b193b3989873917397409840914084a787a380a3879384939073a341a04140319870a9409740a471437197417031)) = box27686_14_gram187_run0 := by decide +kernel

private theorem box27686_14_gram187_run : box27686_14_gram186_left.bind (run row27686Orientation.signs 24 0xba81b193b3989873917397409840914084a787a380a3879384939073a341a04140319870a9409740a471437197417031) = box27686_14_gram187_run0 :=
  box27686_14_gram187_run0_eq

private def box27686_14_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram187_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram187_left : Option (Grid 12) := box27686_14_gram187_leftRows.map Grid.ofRows
private theorem box27686_14_gram187_left_eq : splitChild? row27686Orientation.signs box27686_14_gram187_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram187_left := by decide +kernel

private def box27686_14_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram187_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram187_right : Option (Grid 12) := box27686_14_gram187_rightRows.map Grid.ofRows
private theorem box27686_14_gram187_right_eq : splitChild? row27686Orientation.signs box27686_14_gram187_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram187_right := by decide +kernel

private def box27686_14_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173))).map Grid.toRows)
private def box27686_14_gram188_run0 : Option (Grid 12) := box27686_14_gram188_run0Rows.map Grid.ofRows
private theorem box27686_14_gram188_run0_eq : (box27686_14_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173)) = box27686_14_gram188_run0 := by decide +kernel

private theorem box27686_14_gram188_run : box27686_14_gram187_left.bind (run row27686Orientation.signs 10 0x73a9a9b8a9739873ba81b19887a3b19398739173) = box27686_14_gram188_run0 :=
  box27686_14_gram188_run0_eq

def box27686_14_gram188 : Tree 12 := .close 10 0x73a9a9b8a9739873ba81b19887a3b19398739173
private theorem box27686_14_gram188_checked : box27686_14_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram187_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram188_run (by decide +kernel)

private def box27686_14_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram187_right.bind (run row27686Orientation.signs 29 0x75b975a9a9b8b7a8b793b5739573ba8195b8b398b19885a7b375b7839783a9739873b57385739740b7a8b39887a375a38793b783987375317031))).map Grid.toRows)
private def box27686_14_gram189_run0 : Option (Grid 12) := box27686_14_gram189_run0Rows.map Grid.ofRows
private theorem box27686_14_gram189_run0_eq : (box27686_14_gram187_right.bind (run row27686Orientation.signs 29 0x75b975a9a9b8b7a8b793b5739573ba8195b8b398b19885a7b375b7839783a9739873b57385739740b7a8b39887a375a38793b783987375317031)) = box27686_14_gram189_run0 := by decide +kernel

private theorem box27686_14_gram189_run : box27686_14_gram187_right.bind (run row27686Orientation.signs 29 0x75b975a9a9b8b7a8b793b5739573ba8195b8b398b19885a7b375b7839783a9739873b57385739740b7a8b39887a375a38793b783987375317031) = box27686_14_gram189_run0 :=
  box27686_14_gram189_run0_eq

def box27686_14_gram189 : Tree 12 := .close 29 0x75b975a9a9b8b7a8b793b5739573ba8195b8b398b19885a7b375b7839783a9739873b57385739740b7a8b39887a375a38793b783987375317031
private theorem box27686_14_gram189_checked : box27686_14_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram187_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram189_run (by decide +kernel)

def box27686_14_gram187 : Tree 12 := .split 24 0xba81b193b3989873917397409840914084a787a380a3879384939073a341a04140319870a9409740a471437197417031 3 7 (-20791561235030) box27686_14_gram188 box27686_14_gram189
private theorem box27686_14_gram187_checked : box27686_14_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram186_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram187_run box27686_14_gram187_left_eq box27686_14_gram187_right_eq box27686_14_gram188_checked box27686_14_gram189_checked

private def box27686_14_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram186_right.bind (run row27686Orientation.signs 20 0x98408493847184a787939740981080a3a0519741a341a04150414031a940914375a1a47143717031))).map Grid.toRows)
private def box27686_14_gram190_run0 : Option (Grid 12) := box27686_14_gram190_run0Rows.map Grid.ofRows
private theorem box27686_14_gram190_run0_eq : (box27686_14_gram186_right.bind (run row27686Orientation.signs 20 0x98408493847184a787939740981080a3a0519741a341a04150414031a940914375a1a47143717031)) = box27686_14_gram190_run0 := by decide +kernel

private theorem box27686_14_gram190_run : box27686_14_gram186_right.bind (run row27686Orientation.signs 20 0x98408493847184a787939740981080a3a0519741a341a04150414031a940914375a1a47143717031) = box27686_14_gram190_run0 :=
  box27686_14_gram190_run0_eq

private def box27686_14_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram190_run0 0 0 3 7 (-20791561235030) false).map Grid.toRows)
private def box27686_14_gram190_left : Option (Grid 12) := box27686_14_gram190_leftRows.map Grid.ofRows
private theorem box27686_14_gram190_left_eq : splitChild? row27686Orientation.signs box27686_14_gram190_run0 0 0 3 7 (-20791561235030) false = box27686_14_gram190_left := by decide +kernel

private def box27686_14_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram190_run0 0 0 3 7 (-20791561235030) true).map Grid.toRows)
private def box27686_14_gram190_right : Option (Grid 12) := box27686_14_gram190_rightRows.map Grid.ofRows
private theorem box27686_14_gram190_right_eq : splitChild? row27686Orientation.signs box27686_14_gram190_run0 0 0 3 7 (-20791561235030) true = box27686_14_gram190_right := by decide +kernel

private def box27686_14_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram190_left.bind (run row27686Orientation.signs 24 0x52b6b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83b398a9739873527391733270974087a3a3717031))).map Grid.toRows)
private def box27686_14_gram191_run0 : Option (Grid 12) := box27686_14_gram191_run0Rows.map Grid.ofRows
private theorem box27686_14_gram191_run0_eq : (box27686_14_gram190_left.bind (run row27686Orientation.signs 24 0x52b6b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83b398a9739873527391733270974087a3a3717031)) = box27686_14_gram191_run0 := by decide +kernel

private theorem box27686_14_gram191_run : box27686_14_gram190_left.bind (run row27686Orientation.signs 24 0x52b6b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83b398a9739873527391733270974087a3a3717031) = box27686_14_gram191_run0 :=
  box27686_14_gram191_run0_eq

def box27686_14_gram191 : Tree 12 := .close 24 0x52b6b273b753b3a9a9b8b7a8b573ba81b781b7a8b1988793b193ba83b398a9739873527391733270974087a3a3717031
private theorem box27686_14_gram191_checked : box27686_14_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram191_run (by decide +kernel)

private def box27686_14_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram190_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a38793b7839873b573ba81b781a341a4909740b3a9a9b8b7a881739073ba81b1988793b193b3989783a9739873527391733270974087a390737031))).map Grid.toRows)
private def box27686_14_gram192_run0 : Option (Grid 12) := box27686_14_gram192_run0Rows.map Grid.ofRows
private theorem box27686_14_gram192_run0_eq : (box27686_14_gram190_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a38793b7839873b573ba81b781a341a4909740b3a9a9b8b7a881739073ba81b1988793b193b3989783a9739873527391733270974087a390737031)) = box27686_14_gram192_run0 := by decide +kernel

private def box27686_14_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram192_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094))).map Grid.toRows)
private def box27686_14_gram192_run32 : Option (Grid 12) := box27686_14_gram192_run32Rows.map Grid.ofRows
private theorem box27686_14_gram192_run32_eq : (box27686_14_gram192_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094)) = box27686_14_gram192_run32 := by decide +kernel

private theorem box27686_14_gram192_run : box27686_14_gram190_right.bind (run row27686Orientation.signs 46 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a38793b7839873b573ba81b781a341a4909740b3a9a9b8b7a881739073ba81b1988793b193b3989783a9739873527391733270974087a390737031) = box27686_14_gram192_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a38793b7839873b573ba81b781a341a4909740b3a9a9b8b7a881739073ba81b1988793b193b3989783a9739873527391733270974087a390737031 box27686_14_gram192_run0_eq (box27686_14_gram192_run32_eq)

def box27686_14_gram192 : Tree 12 := .close 46 0x52b6b265b573b2735273b7813270b7a8b198b39752b6b375b2657094917497a387a38793b7839873b573ba81b781a341a4909740b3a9a9b8b7a881739073ba81b1988793b193b3989783a9739873527391733270974087a390737031
private theorem box27686_14_gram192_checked : box27686_14_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram192_run (by decide +kernel)

def box27686_14_gram190 : Tree 12 := .split 20 0x98408493847184a787939740981080a3a0519741a341a04150414031a940914375a1a47143717031 3 7 (-20791561235030) box27686_14_gram191 box27686_14_gram192
private theorem box27686_14_gram190_checked : box27686_14_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram186_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram190_run box27686_14_gram190_left_eq box27686_14_gram190_right_eq box27686_14_gram191_checked box27686_14_gram192_checked

def box27686_14_gram186 : Tree 12 := .split 5 0x87a380a3a451a931a031 1 7 (-137029133327611) box27686_14_gram187 box27686_14_gram190
private theorem box27686_14_gram186_checked : box27686_14_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram185_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram186_run box27686_14_gram186_left_eq box27686_14_gram186_right_eq box27686_14_gram187_checked box27686_14_gram190_checked

private def box27686_14_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram185_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram193_run0 : Option (Grid 12) := box27686_14_gram193_run0Rows.map Grid.ofRows
private theorem box27686_14_gram193_run0_eq : (box27686_14_gram185_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram193_run0 := by decide +kernel

private theorem box27686_14_gram193_run : box27686_14_gram185_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram193_run0 :=
  box27686_14_gram193_run0_eq

def box27686_14_gram193 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram193_checked : box27686_14_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram185_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram193_run (by decide +kernel)

def box27686_14_gram185 : Tree 12 := .split 0 0x0 1 10 (183382146069542) box27686_14_gram186 box27686_14_gram193
private theorem box27686_14_gram185_checked : box27686_14_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram184_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram185_run box27686_14_gram185_left_eq box27686_14_gram185_right_eq box27686_14_gram186_checked box27686_14_gram193_checked

private def box27686_14_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram184_right.bind (run row27686Orientation.signs 2 0x50737031))).map Grid.toRows)
private def box27686_14_gram194_run0 : Option (Grid 12) := box27686_14_gram194_run0Rows.map Grid.ofRows
private theorem box27686_14_gram194_run0_eq : (box27686_14_gram184_right.bind (run row27686Orientation.signs 2 0x50737031)) = box27686_14_gram194_run0 := by decide +kernel

private theorem box27686_14_gram194_run : box27686_14_gram184_right.bind (run row27686Orientation.signs 2 0x50737031) = box27686_14_gram194_run0 :=
  box27686_14_gram194_run0_eq

private def box27686_14_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram194_run0 0 0 1 10 (183382146069542) false).map Grid.toRows)
private def box27686_14_gram194_left : Option (Grid 12) := box27686_14_gram194_leftRows.map Grid.ofRows
private theorem box27686_14_gram194_left_eq : splitChild? row27686Orientation.signs box27686_14_gram194_run0 0 0 1 10 (183382146069542) false = box27686_14_gram194_left := by decide +kernel

private def box27686_14_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram194_run0 0 0 1 10 (183382146069542) true).map Grid.toRows)
private def box27686_14_gram194_right : Option (Grid 12) := box27686_14_gram194_rightRows.map Grid.ofRows
private theorem box27686_14_gram194_right_eq : splitChild? row27686Orientation.signs box27686_14_gram194_run0 0 0 1 10 (183382146069542) true = box27686_14_gram194_right := by decide +kernel

private def box27686_14_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram194_left.bind (run row27686Orientation.signs 4 0x87a375a39541a051))).map Grid.toRows)
private def box27686_14_gram195_run0 : Option (Grid 12) := box27686_14_gram195_run0Rows.map Grid.ofRows
private theorem box27686_14_gram195_run0_eq : (box27686_14_gram194_left.bind (run row27686Orientation.signs 4 0x87a375a39541a051)) = box27686_14_gram195_run0 := by decide +kernel

private theorem box27686_14_gram195_run : box27686_14_gram194_left.bind (run row27686Orientation.signs 4 0x87a375a39541a051) = box27686_14_gram195_run0 :=
  box27686_14_gram195_run0_eq

private def box27686_14_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram195_run0 0 0 1 7 (-137029133327611) false).map Grid.toRows)
private def box27686_14_gram195_left : Option (Grid 12) := box27686_14_gram195_leftRows.map Grid.ofRows
private theorem box27686_14_gram195_left_eq : splitChild? row27686Orientation.signs box27686_14_gram195_run0 0 0 1 7 (-137029133327611) false = box27686_14_gram195_left := by decide +kernel

private def box27686_14_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram195_run0 0 0 1 7 (-137029133327611) true).map Grid.toRows)
private def box27686_14_gram195_right : Option (Grid 12) := box27686_14_gram195_rightRows.map Grid.ofRows
private theorem box27686_14_gram195_right_eq : splitChild? row27686Orientation.signs box27686_14_gram195_run0 0 0 1 7 (-137029133327611) true = box27686_14_gram195_right := by decide +kernel

private def box27686_14_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram195_left.bind (run row27686Orientation.signs 32 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b398437587a375a38793b7839873a351703187a387935371735140319840974084a7437575a3879384939073a35140319870974043758073a47154715371974175317031))).map Grid.toRows)
private def box27686_14_gram196_run0 : Option (Grid 12) := box27686_14_gram196_run0Rows.map Grid.ofRows
private theorem box27686_14_gram196_run0_eq : (box27686_14_gram195_left.bind (run row27686Orientation.signs 32 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b398437587a375a38793b7839873a351703187a387935371735140319840974084a7437575a3879384939073a35140319870974043758073a47154715371974175317031)) = box27686_14_gram196_run0 := by decide +kernel

private def box27686_14_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram196_run0.bind (run row27686Orientation.signs 24 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b3984375))).map Grid.toRows)
private def box27686_14_gram196_run32 : Option (Grid 12) := box27686_14_gram196_run32Rows.map Grid.ofRows
private theorem box27686_14_gram196_run32_eq : (box27686_14_gram196_run0.bind (run row27686Orientation.signs 24 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b3984375)) = box27686_14_gram196_run32 := by decide +kernel

private theorem box27686_14_gram196_run : box27686_14_gram195_left.bind (run row27686Orientation.signs 56 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b398437587a375a38793b7839873a351703187a387935371735140319840974084a7437575a3879384939073a35140319870974043758073a47154715371974175317031) = box27686_14_gram196_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b398437587a375a38793b7839873a351703187a387935371735140319840974084a7437575a3879384939073a35140319870974043758073a47154715371974175317031 box27686_14_gram196_run0_eq (box27686_14_gram196_run32_eq)

def box27686_14_gram196 : Tree 12 := .close 56 0x95b89873957385738753974085b995b885a7705487a387939873b5739573857354715371735140319740b7a8b398437587a375a38793b7839873a351703187a387935371735140319840974084a7437575a3879384939073a35140319870974043758073a47154715371974175317031
private theorem box27686_14_gram196_checked : box27686_14_gram196.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram195_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram196_run (by decide +kernel)

private def box27686_14_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram195_right.bind (run row27686Orientation.signs 9 0x849398a3a940a341a0414031a47143719741))).map Grid.toRows)
private def box27686_14_gram197_run0 : Option (Grid 12) := box27686_14_gram197_run0Rows.map Grid.ofRows
private theorem box27686_14_gram197_run0_eq : (box27686_14_gram195_right.bind (run row27686Orientation.signs 9 0x849398a3a940a341a0414031a47143719741)) = box27686_14_gram197_run0 := by decide +kernel

private theorem box27686_14_gram197_run : box27686_14_gram195_right.bind (run row27686Orientation.signs 9 0x849398a3a940a341a0414031a47143719741) = box27686_14_gram197_run0 :=
  box27686_14_gram197_run0_eq

private def box27686_14_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram197_run0 0 0 3 7 (3140040204500) false).map Grid.toRows)
private def box27686_14_gram197_left : Option (Grid 12) := box27686_14_gram197_leftRows.map Grid.ofRows
private theorem box27686_14_gram197_left_eq : splitChild? row27686Orientation.signs box27686_14_gram197_run0 0 0 3 7 (3140040204500) false = box27686_14_gram197_left := by decide +kernel

private def box27686_14_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram197_run0 0 0 3 7 (3140040204500) true).map Grid.toRows)
private def box27686_14_gram197_right : Option (Grid 12) := box27686_14_gram197_rightRows.map Grid.ofRows
private theorem box27686_14_gram197_right_eq : splitChild? row27686Orientation.signs box27686_14_gram197_run0 0 0 3 7 (3140040204500) true = box27686_14_gram197_right := by decide +kernel

private def box27686_14_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram197_left.bind (run row27686Orientation.signs 18 0xb3988793987398409740914090738073847184a7879398714031974087a3914343717031))).map Grid.toRows)
private def box27686_14_gram198_run0 : Option (Grid 12) := box27686_14_gram198_run0Rows.map Grid.ofRows
private theorem box27686_14_gram198_run0_eq : (box27686_14_gram197_left.bind (run row27686Orientation.signs 18 0xb3988793987398409740914090738073847184a7879398714031974087a3914343717031)) = box27686_14_gram198_run0 := by decide +kernel

private theorem box27686_14_gram198_run : box27686_14_gram197_left.bind (run row27686Orientation.signs 18 0xb3988793987398409740914090738073847184a7879398714031974087a3914343717031) = box27686_14_gram198_run0 :=
  box27686_14_gram198_run0_eq

private def box27686_14_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram198_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram198_left : Option (Grid 12) := box27686_14_gram198_leftRows.map Grid.ofRows
private theorem box27686_14_gram198_left_eq : splitChild? row27686Orientation.signs box27686_14_gram198_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram198_left := by decide +kernel

private def box27686_14_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram198_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram198_right : Option (Grid 12) := box27686_14_gram198_rightRows.map Grid.ofRows
private theorem box27686_14_gram198_right_eq : splitChild? row27686Orientation.signs box27686_14_gram198_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram198_right := by decide +kernel

private def box27686_14_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram198_left.bind (run row27686Orientation.signs 32 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba98a983a973987395738573ba8185719740b1988793b193987391734031974087a375a3a371537143717031))).map Grid.toRows)
private def box27686_14_gram199_run0 : Option (Grid 12) := box27686_14_gram199_run0Rows.map Grid.ofRows
private theorem box27686_14_gram199_run0_eq : (box27686_14_gram198_left.bind (run row27686Orientation.signs 32 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba98a983a973987395738573ba8185719740b1988793b193987391734031974087a375a3a371537143717031)) = box27686_14_gram199_run0 := by decide +kernel

private def box27686_14_gram199_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram199_run0.bind (run row27686Orientation.signs 1 0xb873))).map Grid.toRows)
private def box27686_14_gram199_run32 : Option (Grid 12) := box27686_14_gram199_run32Rows.map Grid.ofRows
private theorem box27686_14_gram199_run32_eq : (box27686_14_gram199_run0.bind (run row27686Orientation.signs 1 0xb873)) = box27686_14_gram199_run32 := by decide +kernel

private theorem box27686_14_gram199_run : box27686_14_gram198_left.bind (run row27686Orientation.signs 33 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba98a983a973987395738573ba8185719740b1988793b193987391734031974087a375a3a371537143717031) = box27686_14_gram199_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba98a983a973987395738573ba8185719740b1988793b193987391734031974087a375a3a371537143717031 box27686_14_gram199_run0_eq (box27686_14_gram199_run32_eq)

def box27686_14_gram199 : Tree 12 := .close 33 0xb873b7538753537185b975b9b3a9a9b895b8b7a8b5a8ba98a983a973987395738573ba8185719740b1988793b193987391734031974087a375a3a371537143717031
private theorem box27686_14_gram199_checked : box27686_14_gram199.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram198_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram199_run (by decide +kernel)

private def box27686_14_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram198_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573ba81b781b7a8b398b1988793b1939873a2738273527391738173ba813270974087a375a3b19391739073a3717031))).map Grid.toRows)
private def box27686_14_gram200_run0 : Option (Grid 12) := box27686_14_gram200_run0Rows.map Grid.ofRows
private theorem box27686_14_gram200_run0_eq : (box27686_14_gram198_right.bind (run row27686Orientation.signs 32 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573ba81b781b7a8b398b1988793b1939873a2738273527391738173ba813270974087a375a3b19391739073a3717031)) = box27686_14_gram200_run0 := by decide +kernel

private def box27686_14_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram200_run0.bind (run row27686Orientation.signs 3 0xb753b562b732))).map Grid.toRows)
private def box27686_14_gram200_run32 : Option (Grid 12) := box27686_14_gram200_run32Rows.map Grid.ofRows
private theorem box27686_14_gram200_run32_eq : (box27686_14_gram200_run0.bind (run row27686Orientation.signs 3 0xb753b562b732)) = box27686_14_gram200_run32 := by decide +kernel

private theorem box27686_14_gram200_run : box27686_14_gram198_right.bind (run row27686Orientation.signs 35 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573ba81b781b7a8b398b1988793b1939873a2738273527391738173ba813270974087a375a3b19391739073a3717031) = box27686_14_gram200_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573ba81b781b7a8b398b1988793b1939873a2738273527391738173ba813270974087a375a3b19391739073a3717031 box27686_14_gram200_run0_eq (box27686_14_gram200_run32_eq)

def box27686_14_gram200 : Tree 12 := .close 35 0xb753b562b732b3a9a9b8b7a8b2a852b6b265b2a3a973b573ba81b781b7a8b398b1988793b1939873a2738273527391738173ba813270974087a375a3b19391739073a3717031
private theorem box27686_14_gram200_checked : box27686_14_gram200.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram198_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram200_run (by decide +kernel)

def box27686_14_gram198 : Tree 12 := .split 18 0xb3988793987398409740914090738073847184a7879398714031974087a3914343717031 1 7 (-125440880142128) box27686_14_gram199 box27686_14_gram200
private theorem box27686_14_gram198_checked : box27686_14_gram198.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram197_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram198_run box27686_14_gram198_left_eq box27686_14_gram198_right_eq box27686_14_gram199_checked box27686_14_gram200_checked

private def box27686_14_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram197_right.bind (run row27686Orientation.signs 10 0x9840847184a787939840974084a787a380737031))).map Grid.toRows)
private def box27686_14_gram201_run0 : Option (Grid 12) := box27686_14_gram201_run0Rows.map Grid.ofRows
private theorem box27686_14_gram201_run0_eq : (box27686_14_gram197_right.bind (run row27686Orientation.signs 10 0x9840847184a787939840974084a787a380737031)) = box27686_14_gram201_run0 := by decide +kernel

private theorem box27686_14_gram201_run : box27686_14_gram197_right.bind (run row27686Orientation.signs 10 0x9840847184a787939840974084a787a380737031) = box27686_14_gram201_run0 :=
  box27686_14_gram201_run0_eq

private def box27686_14_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram201_run0 0 0 1 7 (-125440880142128) false).map Grid.toRows)
private def box27686_14_gram201_left : Option (Grid 12) := box27686_14_gram201_leftRows.map Grid.ofRows
private theorem box27686_14_gram201_left_eq : splitChild? row27686Orientation.signs box27686_14_gram201_run0 0 0 1 7 (-125440880142128) false = box27686_14_gram201_left := by decide +kernel

private def box27686_14_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram201_run0 0 0 1 7 (-125440880142128) true).map Grid.toRows)
private def box27686_14_gram201_right : Option (Grid 12) := box27686_14_gram201_rightRows.map Grid.ofRows
private theorem box27686_14_gram201_right_eq : splitChild? row27686Orientation.signs box27686_14_gram201_run0 0 0 1 7 (-125440880142128) true = box27686_14_gram201_right := by decide +kernel

private def box27686_14_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031))).map Grid.toRows)
private def box27686_14_gram202_run0 : Option (Grid 12) := box27686_14_gram202_run0Rows.map Grid.ofRows
private theorem box27686_14_gram202_run0_eq : (box27686_14_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031)) = box27686_14_gram202_run0 := by decide +kernel

private theorem box27686_14_gram202_run : box27686_14_gram201_left.bind (run row27686Orientation.signs 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031) = box27686_14_gram202_run0 :=
  box27686_14_gram202_run0_eq

def box27686_14_gram202 : Tree 12 := .close 22 0x85b995b885a787939873b573957385739740b7a8b39887a375a38793b7839873a34140319740437175317031
private theorem box27686_14_gram202_checked : box27686_14_gram202.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram201_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram202_run (by decide +kernel)

private def box27686_14_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram201_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917353719740b3989873a27321739073a34140313270974087a39073a471a37143717031))).map Grid.toRows)
private def box27686_14_gram203_run0 : Option (Grid 12) := box27686_14_gram203_run0Rows.map Grid.ofRows
private theorem box27686_14_gram203_run0_eq : (box27686_14_gram201_right.bind (run row27686Orientation.signs 32 0xa15252b6b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917353719740b3989873a27321739073a34140313270974087a39073a471a37143717031)) = box27686_14_gram203_run0 := by decide +kernel

private def box27686_14_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram203_run0.bind (run row27686Orientation.signs 2 0xa15252b6))).map Grid.toRows)
private def box27686_14_gram203_run32 : Option (Grid 12) := box27686_14_gram203_run32Rows.map Grid.ofRows
private theorem box27686_14_gram203_run32_eq : (box27686_14_gram203_run0.bind (run row27686Orientation.signs 2 0xa15252b6)) = box27686_14_gram203_run32 := by decide +kernel

private theorem box27686_14_gram203_run : box27686_14_gram201_right.bind (run row27686Orientation.signs 34 0xa15252b6b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917353719740b3989873a27321739073a34140313270974087a39073a471a37143717031) = box27686_14_gram203_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa15252b6b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917353719740b3989873a27321739073a34140313270974087a39073a471a37143717031 box27686_14_gram203_run0_eq (box27686_14_gram203_run32_eq)

def box27686_14_gram203 : Tree 12 := .close 34 0xa15252b6b2a3b5735273ba81b7815371b7a8b398b19875a38793b193ba839873917353719740b3989873a27321739073a34140313270974087a39073a471a37143717031
private theorem box27686_14_gram203_checked : box27686_14_gram203.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram201_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram203_run (by decide +kernel)

def box27686_14_gram201 : Tree 12 := .split 10 0x9840847184a787939840974084a787a380737031 1 7 (-125440880142128) box27686_14_gram202 box27686_14_gram203
private theorem box27686_14_gram201_checked : box27686_14_gram201.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram197_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram201_run box27686_14_gram201_left_eq box27686_14_gram201_right_eq box27686_14_gram202_checked box27686_14_gram203_checked

def box27686_14_gram197 : Tree 12 := .split 9 0x849398a3a940a341a0414031a47143719741 3 7 (3140040204500) box27686_14_gram198 box27686_14_gram201
private theorem box27686_14_gram197_checked : box27686_14_gram197.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram195_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram197_run box27686_14_gram197_left_eq box27686_14_gram197_right_eq box27686_14_gram198_checked box27686_14_gram201_checked

def box27686_14_gram195 : Tree 12 := .split 4 0x87a375a39541a051 1 7 (-137029133327611) box27686_14_gram196 box27686_14_gram197
private theorem box27686_14_gram195_checked : box27686_14_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram194_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram195_run box27686_14_gram195_left_eq box27686_14_gram195_right_eq box27686_14_gram196_checked box27686_14_gram197_checked

private def box27686_14_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram194_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_14_gram204_run0 : Option (Grid 12) := box27686_14_gram204_run0Rows.map Grid.ofRows
private theorem box27686_14_gram204_run0_eq : (box27686_14_gram194_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_14_gram204_run0 := by decide +kernel

private theorem box27686_14_gram204_run : box27686_14_gram194_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_14_gram204_run0 :=
  box27686_14_gram204_run0_eq

def box27686_14_gram204 : Tree 12 := .close 1 0xa031
private theorem box27686_14_gram204_checked : box27686_14_gram204.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram194_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram204_run (by decide +kernel)

def box27686_14_gram194 : Tree 12 := .split 2 0x50737031 1 10 (183382146069542) box27686_14_gram195 box27686_14_gram204
private theorem box27686_14_gram194_checked : box27686_14_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram194_run box27686_14_gram194_left_eq box27686_14_gram194_right_eq box27686_14_gram195_checked box27686_14_gram204_checked

def box27686_14_gram184 : Tree 12 := .split 2 0x43755471 3 7 (-8825760515265) box27686_14_gram185 box27686_14_gram194
private theorem box27686_14_gram184_checked : box27686_14_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram182_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram184_run box27686_14_gram184_left_eq box27686_14_gram184_right_eq box27686_14_gram185_checked box27686_14_gram194_checked

def box27686_14_gram182 : Tree 12 := .split 4 0x75a3a451a351a931 1 7 (-160205639698577) box27686_14_gram183 box27686_14_gram184
theorem box27686_14_gram182_checked : box27686_14_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram114_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram182_run box27686_14_gram182_left_eq box27686_14_gram182_right_eq box27686_14_gram183_checked box27686_14_gram184_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
