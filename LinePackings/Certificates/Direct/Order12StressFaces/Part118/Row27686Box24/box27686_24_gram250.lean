module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram156_right.bind (run row27686Orientation.signs 3 0x75a3a351a931))).map Grid.toRows)
private def box27686_24_gram250_run0 : Option (Grid 12) := box27686_24_gram250_run0Rows.map Grid.ofRows
private theorem box27686_24_gram250_run0_eq : (box27686_24_gram156_right.bind (run row27686Orientation.signs 3 0x75a3a351a931)) = box27686_24_gram250_run0 := by decide +kernel

private theorem box27686_24_gram250_run : box27686_24_gram156_right.bind (run row27686Orientation.signs 3 0x75a3a351a931) = box27686_24_gram250_run0 :=
  box27686_24_gram250_run0_eq

private def box27686_24_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram250_run0 0 0 1 7 (-161611321209616) false).map Grid.toRows)
private def box27686_24_gram250_left : Option (Grid 12) := box27686_24_gram250_leftRows.map Grid.ofRows
private theorem box27686_24_gram250_left_eq : splitChild? row27686Orientation.signs box27686_24_gram250_run0 0 0 1 7 (-161611321209616) false = box27686_24_gram250_left := by decide +kernel

private def box27686_24_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram250_run0 0 0 1 7 (-161611321209616) true).map Grid.toRows)
private def box27686_24_gram250_right : Option (Grid 12) := box27686_24_gram250_rightRows.map Grid.ofRows
private theorem box27686_24_gram250_right_eq : splitChild? row27686Orientation.signs box27686_24_gram250_run0 0 0 1 7 (-161611321209616) true = box27686_24_gram250_right := by decide +kernel

private def box27686_24_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram250_left.bind (run row27686Orientation.signs 16 0x73a8a37575a387935371a35198709740713053a787a380a3a073735170517531))).map Grid.toRows)
private def box27686_24_gram251_run0 : Option (Grid 12) := box27686_24_gram251_run0Rows.map Grid.ofRows
private theorem box27686_24_gram251_run0_eq : (box27686_24_gram250_left.bind (run row27686Orientation.signs 16 0x73a8a37575a387935371a35198709740713053a787a380a3a073735170517531)) = box27686_24_gram251_run0 := by decide +kernel

private theorem box27686_24_gram251_run : box27686_24_gram250_left.bind (run row27686Orientation.signs 16 0x73a8a37575a387935371a35198709740713053a787a380a3a073735170517531) = box27686_24_gram251_run0 :=
  box27686_24_gram251_run0_eq

def box27686_24_gram251 : Tree 12 := .close 16 0x73a8a37575a387935371a35198709740713053a787a380a3a073735170517531
private theorem box27686_24_gram251_checked : box27686_24_gram251.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram250_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram251_run (by decide +kernel)

private def box27686_24_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram250_right.bind (run row27686Orientation.signs 2 0x43755471))).map Grid.toRows)
private def box27686_24_gram252_run0 : Option (Grid 12) := box27686_24_gram252_run0Rows.map Grid.ofRows
private theorem box27686_24_gram252_run0_eq : (box27686_24_gram250_right.bind (run row27686Orientation.signs 2 0x43755471)) = box27686_24_gram252_run0 := by decide +kernel

private theorem box27686_24_gram252_run : box27686_24_gram250_right.bind (run row27686Orientation.signs 2 0x43755471) = box27686_24_gram252_run0 :=
  box27686_24_gram252_run0_eq

private def box27686_24_gram252_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram252_run0 0 0 3 7 (-4380063903354) false).map Grid.toRows)
private def box27686_24_gram252_left : Option (Grid 12) := box27686_24_gram252_leftRows.map Grid.ofRows
private theorem box27686_24_gram252_left_eq : splitChild? row27686Orientation.signs box27686_24_gram252_run0 0 0 3 7 (-4380063903354) false = box27686_24_gram252_left := by decide +kernel

private def box27686_24_gram252_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram252_run0 0 0 3 7 (-4380063903354) true).map Grid.toRows)
private def box27686_24_gram252_right : Option (Grid 12) := box27686_24_gram252_rightRows.map Grid.ofRows
private theorem box27686_24_gram252_right_eq : splitChild? row27686Orientation.signs box27686_24_gram252_run0 0 0 3 7 (-4380063903354) true = box27686_24_gram252_right := by decide +kernel

private def box27686_24_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram252_left.bind (run row27686Orientation.signs 1 0x8073))).map Grid.toRows)
private def box27686_24_gram253_run0 : Option (Grid 12) := box27686_24_gram253_run0Rows.map Grid.ofRows
private theorem box27686_24_gram253_run0_eq : (box27686_24_gram252_left.bind (run row27686Orientation.signs 1 0x8073)) = box27686_24_gram253_run0 := by decide +kernel

private theorem box27686_24_gram253_run : box27686_24_gram252_left.bind (run row27686Orientation.signs 1 0x8073) = box27686_24_gram253_run0 :=
  box27686_24_gram253_run0_eq

private def box27686_24_gram253_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram253_run0 0 0 1 10 (185678623163833) false).map Grid.toRows)
private def box27686_24_gram253_left : Option (Grid 12) := box27686_24_gram253_leftRows.map Grid.ofRows
private theorem box27686_24_gram253_left_eq : splitChild? row27686Orientation.signs box27686_24_gram253_run0 0 0 1 10 (185678623163833) false = box27686_24_gram253_left := by decide +kernel

private def box27686_24_gram253_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram253_run0 0 0 1 10 (185678623163833) true).map Grid.toRows)
private def box27686_24_gram253_right : Option (Grid 12) := box27686_24_gram253_rightRows.map Grid.ofRows
private theorem box27686_24_gram253_right_eq : splitChild? row27686Orientation.signs box27686_24_gram253_run0 0 0 1 10 (185678623163833) true = box27686_24_gram253_right := by decide +kernel

private def box27686_24_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram253_left.bind (run row27686Orientation.signs 7 0x87a381a380a3a341a471a451a031))).map Grid.toRows)
private def box27686_24_gram254_run0 : Option (Grid 12) := box27686_24_gram254_run0Rows.map Grid.ofRows
private theorem box27686_24_gram254_run0_eq : (box27686_24_gram253_left.bind (run row27686Orientation.signs 7 0x87a381a380a3a341a471a451a031)) = box27686_24_gram254_run0 := by decide +kernel

private theorem box27686_24_gram254_run : box27686_24_gram253_left.bind (run row27686Orientation.signs 7 0x87a381a380a3a341a471a451a031) = box27686_24_gram254_run0 :=
  box27686_24_gram254_run0_eq

private def box27686_24_gram254_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram254_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram254_left : Option (Grid 12) := box27686_24_gram254_leftRows.map Grid.ofRows
private theorem box27686_24_gram254_left_eq : splitChild? row27686Orientation.signs box27686_24_gram254_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram254_left := by decide +kernel

private def box27686_24_gram254_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram254_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram254_right : Option (Grid 12) := box27686_24_gram254_rightRows.map Grid.ofRows
private theorem box27686_24_gram254_right_eq : splitChild? row27686Orientation.signs box27686_24_gram254_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram254_right := by decide +kernel

private def box27686_24_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram254_left.bind (run row27686Orientation.signs 24 0xb3989873a351984097408793849380a184715371a051403198708470a9409740507387a175a184a1a471437197417031))).map Grid.toRows)
private def box27686_24_gram255_run0 : Option (Grid 12) := box27686_24_gram255_run0Rows.map Grid.ofRows
private theorem box27686_24_gram255_run0_eq : (box27686_24_gram254_left.bind (run row27686Orientation.signs 24 0xb3989873a351984097408793849380a184715371a051403198708470a9409740507387a175a184a1a471437197417031)) = box27686_24_gram255_run0 := by decide +kernel

private theorem box27686_24_gram255_run : box27686_24_gram254_left.bind (run row27686Orientation.signs 24 0xb3989873a351984097408793849380a184715371a051403198708470a9409740507387a175a184a1a471437197417031) = box27686_24_gram255_run0 :=
  box27686_24_gram255_run0_eq

private def box27686_24_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram255_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram255_left : Option (Grid 12) := box27686_24_gram255_leftRows.map Grid.ofRows
private theorem box27686_24_gram255_left_eq : splitChild? row27686Orientation.signs box27686_24_gram255_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram255_left := by decide +kernel

private def box27686_24_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram255_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram255_right : Option (Grid 12) := box27686_24_gram255_rightRows.map Grid.ofRows
private theorem box27686_24_gram255_right_eq : splitChild? row27686Orientation.signs box27686_24_gram255_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram255_right := by decide +kernel

private def box27686_24_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram255_left.bind (run row27686Orientation.signs 32 0xa175719475b397a375a391a3b793b753a341a490b3a9a9b8b375b7a3b783a973b573ba81b7819740b7a8b398b1988793b1939873ba8140319740b39887a375a3b19398739173907343717031))).map Grid.toRows)
private def box27686_24_gram256_run0 : Option (Grid 12) := box27686_24_gram256_run0Rows.map Grid.ofRows
private theorem box27686_24_gram256_run0_eq : (box27686_24_gram255_left.bind (run row27686Orientation.signs 32 0xa175719475b397a375a391a3b793b753a341a490b3a9a9b8b375b7a3b783a973b573ba81b7819740b7a8b398b1988793b1939873ba8140319740b39887a375a3b19398739173907343717031)) = box27686_24_gram256_run0 := by decide +kernel

private def box27686_24_gram256_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram256_run0.bind (run row27686Orientation.signs 6 0xa175719475b397a375a391a3))).map Grid.toRows)
private def box27686_24_gram256_run32 : Option (Grid 12) := box27686_24_gram256_run32Rows.map Grid.ofRows
private theorem box27686_24_gram256_run32_eq : (box27686_24_gram256_run0.bind (run row27686Orientation.signs 6 0xa175719475b397a375a391a3)) = box27686_24_gram256_run32 := by decide +kernel

private theorem box27686_24_gram256_run : box27686_24_gram255_left.bind (run row27686Orientation.signs 38 0xa175719475b397a375a391a3b793b753a341a490b3a9a9b8b375b7a3b783a973b573ba81b7819740b7a8b398b1988793b1939873ba8140319740b39887a375a3b19398739173907343717031) = box27686_24_gram256_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xa175719475b397a375a391a3b793b753a341a490b3a9a9b8b375b7a3b783a973b573ba81b7819740b7a8b398b1988793b1939873ba8140319740b39887a375a3b19398739173907343717031 box27686_24_gram256_run0_eq (box27686_24_gram256_run32_eq)

def box27686_24_gram256 : Tree 12 := .close 38 0xa175719475b397a375a391a3b793b753a341a490b3a9a9b8b375b7a3b783a973b573ba81b7819740b7a8b398b1988793b1939873ba8140319740b39887a375a3b19398739173907343717031
private theorem box27686_24_gram256_checked : box27686_24_gram256.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram255_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram256_run (by decide +kernel)

private def box27686_24_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram255_right.bind (run row27686Orientation.signs 32 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a9739873ba815371a3514031b3a9b7a8b398b198437587a375a38793b193ba83a983a97398739173a07354715371a3519740b39887a375a398739073537175317031))).map Grid.toRows)
private def box27686_24_gram257_run0 : Option (Grid 12) := box27686_24_gram257_run0Rows.map Grid.ofRows
private theorem box27686_24_gram257_run0_eq : (box27686_24_gram255_right.bind (run row27686Orientation.signs 32 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a9739873ba815371a3514031b3a9b7a8b398b198437587a375a38793b193ba83a983a97398739173a07354715371a3519740b39887a375a398739073537175317031)) = box27686_24_gram257_run0 := by decide +kernel

private def box27686_24_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram257_run0.bind (run row27686Orientation.signs 16 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a973))).map Grid.toRows)
private def box27686_24_gram257_run32 : Option (Grid 12) := box27686_24_gram257_run32Rows.map Grid.ofRows
private theorem box27686_24_gram257_run32_eq : (box27686_24_gram257_run0.bind (run row27686Orientation.signs 16 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a973)) = box27686_24_gram257_run32 := by decide +kernel

private theorem box27686_24_gram257_run : box27686_24_gram255_right.bind (run row27686Orientation.signs 48 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a9739873ba815371a3514031b3a9b7a8b398b198437587a375a38793b193ba83a983a97398739173a07354715371a3519740b39887a375a398739073537175317031) = box27686_24_gram257_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a9739873ba815371a3514031b3a9b7a8b398b198437587a375a38793b193ba83a983a97398739173a07354715371a3519740b39887a375a398739073537175317031 box27686_24_gram257_run0_eq (box27686_24_gram257_run32_eq)

def box27686_24_gram257 : Tree 12 := .close 48 0xa175719475b397a375a3b793a341a4909740b3a9a9b8b7a8b37575a3b783a9739873ba815371a3514031b3a9b7a8b398b198437587a375a38793b193ba83a983a97398739173a07354715371a3519740b39887a375a398739073537175317031
private theorem box27686_24_gram257_checked : box27686_24_gram257.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram255_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram257_run (by decide +kernel)

def box27686_24_gram255 : Tree 12 := .split 24 0xb3989873a351984097408793849380a184715371a051403198708470a9409740507387a175a184a1a471437197417031 3 7 (-16201502563272) box27686_24_gram256 box27686_24_gram257
private theorem box27686_24_gram255_checked : box27686_24_gram255.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram254_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram255_run box27686_24_gram255_left_eq box27686_24_gram255_right_eq box27686_24_gram256_checked box27686_24_gram257_checked

private def box27686_24_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram254_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371))).map Grid.toRows)
private def box27686_24_gram258_run0 : Option (Grid 12) := box27686_24_gram258_run0Rows.map Grid.ofRows
private theorem box27686_24_gram258_run0_eq : (box27686_24_gram254_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371)) = box27686_24_gram258_run0 := by decide +kernel

private theorem box27686_24_gram258_run : box27686_24_gram254_right.bind (run row27686Orientation.signs 10 0x9840849384719741981084a7914387a1a4714371) = box27686_24_gram258_run0 :=
  box27686_24_gram258_run0_eq

private def box27686_24_gram258_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram258_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram258_left : Option (Grid 12) := box27686_24_gram258_leftRows.map Grid.ofRows
private theorem box27686_24_gram258_left_eq : splitChild? row27686Orientation.signs box27686_24_gram258_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram258_left := by decide +kernel

private def box27686_24_gram258_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram258_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram258_right : Option (Grid 12) := box27686_24_gram258_rightRows.map Grid.ofRows
private theorem box27686_24_gram258_right_eq : splitChild? row27686Orientation.signs box27686_24_gram258_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram258_right := by decide +kernel

private def box27686_24_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram258_left.bind (run row27686Orientation.signs 32 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8a97398739073ba81a031b19887a381a3b193a983978398739173403197409140b3989873a073907375a14371a34170314031974087a375a371a3a37143717031))).map Grid.toRows)
private def box27686_24_gram259_run0 : Option (Grid 12) := box27686_24_gram259_run0Rows.map Grid.ofRows
private theorem box27686_24_gram259_run0_eq : (box27686_24_gram258_left.bind (run row27686Orientation.signs 32 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8a97398739073ba81a031b19887a381a3b193a983978398739173403197409140b3989873a073907375a14371a34170314031974087a375a371a3a37143717031)) = box27686_24_gram259_run0 := by decide +kernel

private def box27686_24_gram259_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram259_run0.bind (run row27686Orientation.signs 32 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8))).map Grid.toRows)
private def box27686_24_gram259_run32 : Option (Grid 12) := box27686_24_gram259_run32Rows.map Grid.ofRows
private theorem box27686_24_gram259_run32_eq : (box27686_24_gram259_run0.bind (run row27686Orientation.signs 32 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8)) = box27686_24_gram259_run32 := by decide +kernel

private def box27686_24_gram259_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram259_run32.bind (run row27686Orientation.signs 15 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a073))).map Grid.toRows)
private def box27686_24_gram259_run64 : Option (Grid 12) := box27686_24_gram259_run64Rows.map Grid.ofRows
private theorem box27686_24_gram259_run64_eq : (box27686_24_gram259_run32.bind (run row27686Orientation.signs 15 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a073)) = box27686_24_gram259_run64 := by decide +kernel

private theorem box27686_24_gram259_run : box27686_24_gram258_left.bind (run row27686Orientation.signs 79 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8a97398739073ba81a031b19887a381a3b193a983978398739173403197409140b3989873a073907375a14371a34170314031974087a375a371a3a37143717031) = box27686_24_gram259_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8a97398739073ba81a031b19887a381a3b193a983978398739173403197409140b3989873a073907375a14371a34170314031974087a375a371a3a37143717031 box27686_24_gram259_run0_eq (run_from_eq row27686Orientation.signs 32 15 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8 box27686_24_gram259_run32_eq (box27686_24_gram259_run64_eq))

def box27686_24_gram259 : Tree 12 := .close 79 0xa98398b1a341a931a490a9b8b198b1a5917497a381a390839873b573a0738091a341a031a490b3a9a9b8b7a8ba987094917497a387a380a3879390839873a0738091a341a931a031a49097407094917497a387a391a390a3a341a490a9b8a97398739073ba81a031b19887a381a3b193a983978398739173403197409140b3989873a073907375a14371a34170314031974087a375a371a3a37143717031
private theorem box27686_24_gram259_checked : box27686_24_gram259.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram258_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram259_run (by decide +kernel)

private def box27686_24_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram258_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_24_gram260_run0 : Option (Grid 12) := box27686_24_gram260_run0Rows.map Grid.ofRows
private theorem box27686_24_gram260_run0_eq : (box27686_24_gram258_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_24_gram260_run0 := by decide +kernel

private theorem box27686_24_gram260_run : box27686_24_gram258_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_24_gram260_run0 :=
  box27686_24_gram260_run0_eq

private def box27686_24_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram260_run0 0 0 1 10 (174315018758163) false).map Grid.toRows)
private def box27686_24_gram260_left : Option (Grid 12) := box27686_24_gram260_leftRows.map Grid.ofRows
private theorem box27686_24_gram260_left_eq : splitChild? row27686Orientation.signs box27686_24_gram260_run0 0 0 1 10 (174315018758163) false = box27686_24_gram260_left := by decide +kernel

private def box27686_24_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram260_run0 0 0 1 10 (174315018758163) true).map Grid.toRows)
private def box27686_24_gram260_right : Option (Grid 12) := box27686_24_gram260_rightRows.map Grid.ofRows
private theorem box27686_24_gram260_right_eq : splitChild? row27686Orientation.signs box27686_24_gram260_run0 0 0 1 10 (174315018758163) true = box27686_24_gram260_right := by decide +kernel

private def box27686_24_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram260_left.bind (run row27686Orientation.signs 7 0xb193b39898739740978387a3a341))).map Grid.toRows)
private def box27686_24_gram261_run0 : Option (Grid 12) := box27686_24_gram261_run0Rows.map Grid.ofRows
private theorem box27686_24_gram261_run0_eq : (box27686_24_gram260_left.bind (run row27686Orientation.signs 7 0xb193b39898739740978387a3a341)) = box27686_24_gram261_run0 := by decide +kernel

private theorem box27686_24_gram261_run : box27686_24_gram260_left.bind (run row27686Orientation.signs 7 0xb193b39898739740978387a3a341) = box27686_24_gram261_run0 :=
  box27686_24_gram261_run0_eq

private def box27686_24_gram261_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram261_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram261_left : Option (Grid 12) := box27686_24_gram261_leftRows.map Grid.ofRows
private theorem box27686_24_gram261_left_eq : splitChild? row27686Orientation.signs box27686_24_gram261_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram261_left := by decide +kernel

private def box27686_24_gram261_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram261_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram261_right : Option (Grid 12) := box27686_24_gram261_rightRows.map Grid.ofRows
private theorem box27686_24_gram261_right_eq : splitChild? row27686Orientation.signs box27686_24_gram261_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram261_right := by decide +kernel

private def box27686_24_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram261_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b3758793ba81b7819740b7a8b19875a381a38793b193a97398739173ba814031a940974087a3907375a1a37153717031))).map Grid.toRows)
private def box27686_24_gram262_run0 : Option (Grid 12) := box27686_24_gram262_run0Rows.map Grid.ofRows
private theorem box27686_24_gram262_run0_eq : (box27686_24_gram261_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b3758793ba81b7819740b7a8b19875a381a38793b193a97398739173ba814031a940974087a3907375a1a37153717031)) = box27686_24_gram262_run0 := by decide +kernel

private theorem box27686_24_gram262_run : box27686_24_gram261_left.bind (run row27686Orientation.signs 29 0xb793b753b3a9a9b8b7a8b3758793ba81b7819740b7a8b19875a381a38793b193a97398739173ba814031a940974087a3907375a1a37153717031) = box27686_24_gram262_run0 :=
  box27686_24_gram262_run0_eq

def box27686_24_gram262 : Tree 12 := .close 29 0xb793b753b3a9a9b8b7a8b3758793ba81b7819740b7a8b19875a381a38793b193a97398739173ba814031a940974087a3907375a1a37153717031
private theorem box27686_24_gram262_checked : box27686_24_gram262.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram261_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram262_run (by decide +kernel)

private def box27686_24_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram261_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273b3a9a9b8ba81b781a940b7a8b398b19881a390a38793b193a983987352739173ba81a341a03140313270a9409740b3a8a073907375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram263_run0 : Option (Grid 12) := box27686_24_gram263_run0Rows.map Grid.ofRows
private theorem box27686_24_gram263_run0_eq : (box27686_24_gram261_right.bind (run row27686Orientation.signs 32 0x52b6b265b2a3b573a273b3a9a9b8ba81b781a940b7a8b398b19881a390a38793b193a983987352739173ba81a341a03140313270a9409740b3a8a073907375a1a471a37143717031)) = box27686_24_gram263_run0 := by decide +kernel

private def box27686_24_gram263_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram263_run0.bind (run row27686Orientation.signs 4 0x52b6b265b2a3b573))).map Grid.toRows)
private def box27686_24_gram263_run32 : Option (Grid 12) := box27686_24_gram263_run32Rows.map Grid.ofRows
private theorem box27686_24_gram263_run32_eq : (box27686_24_gram263_run0.bind (run row27686Orientation.signs 4 0x52b6b265b2a3b573)) = box27686_24_gram263_run32 := by decide +kernel

private theorem box27686_24_gram263_run : box27686_24_gram261_right.bind (run row27686Orientation.signs 36 0x52b6b265b2a3b573a273b3a9a9b8ba81b781a940b7a8b398b19881a390a38793b193a983987352739173ba81a341a03140313270a9409740b3a8a073907375a1a471a37143717031) = box27686_24_gram263_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b2a3b573a273b3a9a9b8ba81b781a940b7a8b398b19881a390a38793b193a983987352739173ba81a341a03140313270a9409740b3a8a073907375a1a471a37143717031 box27686_24_gram263_run0_eq (box27686_24_gram263_run32_eq)

def box27686_24_gram263 : Tree 12 := .close 36 0x52b6b265b2a3b573a273b3a9a9b8ba81b781a940b7a8b398b19881a390a38793b193a983987352739173ba81a341a03140313270a9409740b3a8a073907375a1a471a37143717031
private theorem box27686_24_gram263_checked : box27686_24_gram263.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram261_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram263_run (by decide +kernel)

def box27686_24_gram261 : Tree 12 := .split 7 0xb193b39898739740978387a3a341 1 7 (-128525577849766) box27686_24_gram262 box27686_24_gram263
private theorem box27686_24_gram261_checked : box27686_24_gram261.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram260_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram261_run box27686_24_gram261_left_eq box27686_24_gram261_right_eq box27686_24_gram262_checked box27686_24_gram263_checked

private def box27686_24_gram264_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram260_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram264_run0 : Option (Grid 12) := box27686_24_gram264_run0Rows.map Grid.ofRows
private theorem box27686_24_gram264_run0_eq : (box27686_24_gram260_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram264_run0 := by decide +kernel

private theorem box27686_24_gram264_run : box27686_24_gram260_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram264_run0 :=
  box27686_24_gram264_run0_eq

def box27686_24_gram264 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram264_checked : box27686_24_gram264.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram260_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram264_run (by decide +kernel)

def box27686_24_gram260 : Tree 12 := .split 1 0x7031 1 10 (174315018758163) box27686_24_gram261 box27686_24_gram264
private theorem box27686_24_gram260_checked : box27686_24_gram260.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram258_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram260_run box27686_24_gram260_left_eq box27686_24_gram260_right_eq box27686_24_gram261_checked box27686_24_gram264_checked

def box27686_24_gram258 : Tree 12 := .split 10 0x9840849384719741981084a7914387a1a4714371 3 7 (-16201502563272) box27686_24_gram259 box27686_24_gram260
private theorem box27686_24_gram258_checked : box27686_24_gram258.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram254_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram258_run box27686_24_gram258_left_eq box27686_24_gram258_right_eq box27686_24_gram259_checked box27686_24_gram260_checked

def box27686_24_gram254 : Tree 12 := .split 7 0x87a381a380a3a341a471a451a031 1 7 (-139554158969716) box27686_24_gram255 box27686_24_gram258
private theorem box27686_24_gram254_checked : box27686_24_gram254.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram253_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram254_run box27686_24_gram254_left_eq box27686_24_gram254_right_eq box27686_24_gram255_checked box27686_24_gram258_checked

private def box27686_24_gram265_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram253_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram265_run0 : Option (Grid 12) := box27686_24_gram265_run0Rows.map Grid.ofRows
private theorem box27686_24_gram265_run0_eq : (box27686_24_gram253_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram265_run0 := by decide +kernel

private theorem box27686_24_gram265_run : box27686_24_gram253_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram265_run0 :=
  box27686_24_gram265_run0_eq

def box27686_24_gram265 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram265_checked : box27686_24_gram265.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram253_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram265_run (by decide +kernel)

def box27686_24_gram253 : Tree 12 := .split 1 0x8073 1 10 (185678623163833) box27686_24_gram254 box27686_24_gram265
private theorem box27686_24_gram253_checked : box27686_24_gram253.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram252_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram253_run box27686_24_gram253_left_eq box27686_24_gram253_right_eq box27686_24_gram254_checked box27686_24_gram265_checked

private def box27686_24_gram266_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram252_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_24_gram266_run0 : Option (Grid 12) := box27686_24_gram266_run0Rows.map Grid.ofRows
private theorem box27686_24_gram266_run0_eq : (box27686_24_gram252_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_24_gram266_run0 := by decide +kernel

private theorem box27686_24_gram266_run : box27686_24_gram252_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_24_gram266_run0 :=
  box27686_24_gram266_run0_eq

private def box27686_24_gram266_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram266_run0 0 0 1 10 (185678623163833) false).map Grid.toRows)
private def box27686_24_gram266_left : Option (Grid 12) := box27686_24_gram266_leftRows.map Grid.ofRows
private theorem box27686_24_gram266_left_eq : splitChild? row27686Orientation.signs box27686_24_gram266_run0 0 0 1 10 (185678623163833) false = box27686_24_gram266_left := by decide +kernel

private def box27686_24_gram266_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram266_run0 0 0 1 10 (185678623163833) true).map Grid.toRows)
private def box27686_24_gram266_right : Option (Grid 12) := box27686_24_gram266_rightRows.map Grid.ofRows
private theorem box27686_24_gram266_right_eq : splitChild? row27686Orientation.signs box27686_24_gram266_run0 0 0 1 10 (185678623163833) true = box27686_24_gram266_right := by decide +kernel

private def box27686_24_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram266_left.bind (run row27686Orientation.signs 3 0xa03187a375a3))).map Grid.toRows)
private def box27686_24_gram267_run0 : Option (Grid 12) := box27686_24_gram267_run0Rows.map Grid.ofRows
private theorem box27686_24_gram267_run0_eq : (box27686_24_gram266_left.bind (run row27686Orientation.signs 3 0xa03187a375a3)) = box27686_24_gram267_run0 := by decide +kernel

private theorem box27686_24_gram267_run : box27686_24_gram266_left.bind (run row27686Orientation.signs 3 0xa03187a375a3) = box27686_24_gram267_run0 :=
  box27686_24_gram267_run0_eq

private def box27686_24_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram267_run0 0 0 1 7 (-139554158969716) false).map Grid.toRows)
private def box27686_24_gram267_left : Option (Grid 12) := box27686_24_gram267_leftRows.map Grid.ofRows
private theorem box27686_24_gram267_left_eq : splitChild? row27686Orientation.signs box27686_24_gram267_run0 0 0 1 7 (-139554158969716) false = box27686_24_gram267_left := by decide +kernel

private def box27686_24_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram267_run0 0 0 1 7 (-139554158969716) true).map Grid.toRows)
private def box27686_24_gram267_right : Option (Grid 12) := box27686_24_gram267_rightRows.map Grid.ofRows
private theorem box27686_24_gram267_right_eq : splitChild? row27686Orientation.signs box27686_24_gram267_run0 0 0 1 7 (-139554158969716) true = box27686_24_gram267_right := by decide +kernel

private def box27686_24_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram267_left.bind (run row27686Orientation.signs 6 0x75a3a351753171a553717531))).map Grid.toRows)
private def box27686_24_gram268_run0 : Option (Grid 12) := box27686_24_gram268_run0Rows.map Grid.ofRows
private theorem box27686_24_gram268_run0_eq : (box27686_24_gram267_left.bind (run row27686Orientation.signs 6 0x75a3a351753171a553717531)) = box27686_24_gram268_run0 := by decide +kernel

private theorem box27686_24_gram268_run : box27686_24_gram267_left.bind (run row27686Orientation.signs 6 0x75a3a351753171a553717531) = box27686_24_gram268_run0 :=
  box27686_24_gram268_run0_eq

def box27686_24_gram268 : Tree 12 := .close 6 0x75a3a351753171a553717531
private theorem box27686_24_gram268_checked : box27686_24_gram268.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram267_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram268_run (by decide +kernel)

private def box27686_24_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram267_right.bind (run row27686Orientation.signs 15 0x9840849398408493847198a381a380a3a341a94084a787a1a47143719741))).map Grid.toRows)
private def box27686_24_gram269_run0 : Option (Grid 12) := box27686_24_gram269_run0Rows.map Grid.ofRows
private theorem box27686_24_gram269_run0_eq : (box27686_24_gram267_right.bind (run row27686Orientation.signs 15 0x9840849398408493847198a381a380a3a341a94084a787a1a47143719741)) = box27686_24_gram269_run0 := by decide +kernel

private theorem box27686_24_gram269_run : box27686_24_gram267_right.bind (run row27686Orientation.signs 15 0x9840849398408493847198a381a380a3a341a94084a787a1a47143719741) = box27686_24_gram269_run0 :=
  box27686_24_gram269_run0_eq

private def box27686_24_gram269_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram269_run0 0 0 3 7 (7441374756564) false).map Grid.toRows)
private def box27686_24_gram269_left : Option (Grid 12) := box27686_24_gram269_leftRows.map Grid.ofRows
private theorem box27686_24_gram269_left_eq : splitChild? row27686Orientation.signs box27686_24_gram269_run0 0 0 3 7 (7441374756564) false = box27686_24_gram269_left := by decide +kernel

private def box27686_24_gram269_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram269_run0 0 0 3 7 (7441374756564) true).map Grid.toRows)
private def box27686_24_gram269_right : Option (Grid 12) := box27686_24_gram269_rightRows.map Grid.ofRows
private theorem box27686_24_gram269_right_eq : splitChild? row27686Orientation.signs box27686_24_gram269_run0 0 0 3 7 (7441374756564) true = box27686_24_gram269_right := by decide +kernel

private def box27686_24_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram269_left.bind (run row27686Orientation.signs 6 0x974040319840849343717031))).map Grid.toRows)
private def box27686_24_gram270_run0 : Option (Grid 12) := box27686_24_gram270_run0Rows.map Grid.ofRows
private theorem box27686_24_gram270_run0_eq : (box27686_24_gram269_left.bind (run row27686Orientation.signs 6 0x974040319840849343717031)) = box27686_24_gram270_run0 := by decide +kernel

private theorem box27686_24_gram270_run : box27686_24_gram269_left.bind (run row27686Orientation.signs 6 0x974040319840849343717031) = box27686_24_gram270_run0 :=
  box27686_24_gram270_run0_eq

private def box27686_24_gram270_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram270_run0 0 0 1 10 (174315018758163) false).map Grid.toRows)
private def box27686_24_gram270_left : Option (Grid 12) := box27686_24_gram270_leftRows.map Grid.ofRows
private theorem box27686_24_gram270_left_eq : splitChild? row27686Orientation.signs box27686_24_gram270_run0 0 0 1 10 (174315018758163) false = box27686_24_gram270_left := by decide +kernel

private def box27686_24_gram270_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram270_run0 0 0 1 10 (174315018758163) true).map Grid.toRows)
private def box27686_24_gram270_right : Option (Grid 12) := box27686_24_gram270_rightRows.map Grid.ofRows
private theorem box27686_24_gram270_right_eq : splitChild? row27686Orientation.signs box27686_24_gram270_run0 0 0 1 10 (174315018758163) true = box27686_24_gram270_right := by decide +kernel

private def box27686_24_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram270_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471))).map Grid.toRows)
private def box27686_24_gram271_run0 : Option (Grid 12) := box27686_24_gram271_run0Rows.map Grid.ofRows
private theorem box27686_24_gram271_run0_eq : (box27686_24_gram270_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471)) = box27686_24_gram271_run0 := by decide +kernel

private theorem box27686_24_gram271_run : box27686_24_gram270_left.bind (run row27686Orientation.signs 5 0xb398987387a3a341a471) = box27686_24_gram271_run0 :=
  box27686_24_gram271_run0_eq

private def box27686_24_gram271_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram271_run0 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram271_left : Option (Grid 12) := box27686_24_gram271_leftRows.map Grid.ofRows
private theorem box27686_24_gram271_left_eq : splitChild? row27686Orientation.signs box27686_24_gram271_run0 0 0 1 7 (-128525577849766) false = box27686_24_gram271_left := by decide +kernel

private def box27686_24_gram271_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram271_run0 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram271_right : Option (Grid 12) := box27686_24_gram271_rightRows.map Grid.ofRows
private theorem box27686_24_gram271_right_eq : splitChild? row27686Orientation.signs box27686_24_gram271_run0 0 0 1 7 (-128525577849766) true = box27686_24_gram271_right := by decide +kernel

private def box27686_24_gram272_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram271_left.bind (run row27686Orientation.signs 32 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a88793ba83b7839783a9739873b573a3519740b7a8b39887a375a38793b78398739073ba8153718741a341403197408493b1939073914375a1a471437175317031))).map Grid.toRows)
private def box27686_24_gram272_run0 : Option (Grid 12) := box27686_24_gram272_run0Rows.map Grid.ofRows
private theorem box27686_24_gram272_run0_eq : (box27686_24_gram271_left.bind (run row27686Orientation.signs 32 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a88793ba83b7839783a9739873b573a3519740b7a8b39887a375a38793b78398739073ba8153718741a341403197408493b1939073914375a1a471437175317031)) = box27686_24_gram272_run0 := by decide +kernel

private def box27686_24_gram272_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram272_run0.bind (run row27686Orientation.signs 12 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a8))).map Grid.toRows)
private def box27686_24_gram272_run32 : Option (Grid 12) := box27686_24_gram272_run32Rows.map Grid.ofRows
private theorem box27686_24_gram272_run32_eq : (box27686_24_gram272_run0.bind (run row27686Orientation.signs 12 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a8)) = box27686_24_gram272_run32 := by decide +kernel

private theorem box27686_24_gram272_run : box27686_24_gram271_left.bind (run row27686Orientation.signs 44 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a88793ba83b7839783a9739873b573a3519740b7a8b39887a375a38793b78398739073ba8153718741a341403197408493b1939073914375a1a471437175317031) = box27686_24_gram272_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a88793ba83b7839783a9739873b573a3519740b7a8b39887a375a38793b78398739073ba8153718741a341403197408493b1939073914375a1a471437175317031 box27686_24_gram272_run0_eq (box27686_24_gram272_run32_eq)

def box27686_24_gram272 : Tree 12 := .close 44 0x97b5b79597a375a3b783b5739573b753b3a9a9b895b8b7a88793ba83b7839783a9739873b573a3519740b7a8b39887a375a38793b78398739073ba8153718741a341403197408493b1939073914375a1a471437175317031
private theorem box27686_24_gram272_checked : box27686_24_gram272.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram271_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram272_run (by decide +kernel)

private def box27686_24_gram273_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram271_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b7a8b397b7a387935273ba81b7819740b7a8b398b1988793b193ba839873917390739740b3a85371a3414031327087a381a3907375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram273_run0 : Option (Grid 12) := box27686_24_gram273_run0Rows.map Grid.ofRows
private theorem box27686_24_gram273_run0_eq : (box27686_24_gram271_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b7a8b397b7a387935273ba81b7819740b7a8b398b1988793b193ba839873917390739740b3a85371a3414031327087a381a3907375a1a471a37143717031)) = box27686_24_gram273_run0 := by decide +kernel

private def box27686_24_gram273_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram273_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_24_gram273_run32 : Option (Grid 12) := box27686_24_gram273_run32Rows.map Grid.ofRows
private theorem box27686_24_gram273_run32_eq : (box27686_24_gram273_run0.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_24_gram273_run32 := by decide +kernel

private theorem box27686_24_gram273_run : box27686_24_gram271_right.bind (run row27686Orientation.signs 35 0x52b6b265b573b273b7a8b397b7a387935273ba81b7819740b7a8b398b1988793b193ba839873917390739740b3a85371a3414031327087a381a3907375a1a471a37143717031) = box27686_24_gram273_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b273b7a8b397b7a387935273ba81b7819740b7a8b398b1988793b193ba839873917390739740b3a85371a3414031327087a381a3907375a1a471a37143717031 box27686_24_gram273_run0_eq (box27686_24_gram273_run32_eq)

def box27686_24_gram273 : Tree 12 := .close 35 0x52b6b265b573b273b7a8b397b7a387935273ba81b7819740b7a8b398b1988793b193ba839873917390739740b3a85371a3414031327087a381a3907375a1a471a37143717031
private theorem box27686_24_gram273_checked : box27686_24_gram273.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram271_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram273_run (by decide +kernel)

def box27686_24_gram271 : Tree 12 := .split 5 0xb398987387a3a341a471 1 7 (-128525577849766) box27686_24_gram272 box27686_24_gram273
private theorem box27686_24_gram271_checked : box27686_24_gram271.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram270_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram271_run box27686_24_gram271_left_eq box27686_24_gram271_right_eq box27686_24_gram272_checked box27686_24_gram273_checked

private def box27686_24_gram274_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram270_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram274_run0 : Option (Grid 12) := box27686_24_gram274_run0Rows.map Grid.ofRows
private theorem box27686_24_gram274_run0_eq : (box27686_24_gram270_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram274_run0 := by decide +kernel

private theorem box27686_24_gram274_run : box27686_24_gram270_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram274_run0 :=
  box27686_24_gram274_run0_eq

def box27686_24_gram274 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram274_checked : box27686_24_gram274.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram270_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram274_run (by decide +kernel)

def box27686_24_gram270 : Tree 12 := .split 6 0x974040319840849343717031 1 10 (174315018758163) box27686_24_gram271 box27686_24_gram274
private theorem box27686_24_gram270_checked : box27686_24_gram270.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram269_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram270_run box27686_24_gram270_left_eq box27686_24_gram270_right_eq box27686_24_gram271_checked box27686_24_gram274_checked

private def box27686_24_gram275_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram269_right.bind (run row27686Orientation.signs 3 0x507375317031))).map Grid.toRows)
private def box27686_24_gram275_run0 : Option (Grid 12) := box27686_24_gram275_run0Rows.map Grid.ofRows
private theorem box27686_24_gram275_run0_eq : (box27686_24_gram269_right.bind (run row27686Orientation.signs 3 0x507375317031)) = box27686_24_gram275_run0 := by decide +kernel

private theorem box27686_24_gram275_run : box27686_24_gram269_right.bind (run row27686Orientation.signs 3 0x507375317031) = box27686_24_gram275_run0 :=
  box27686_24_gram275_run0_eq

private def box27686_24_gram275_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram275_run0 0 0 1 10 (174315018758163) false).map Grid.toRows)
private def box27686_24_gram275_left : Option (Grid 12) := box27686_24_gram275_leftRows.map Grid.ofRows
private theorem box27686_24_gram275_left_eq : splitChild? row27686Orientation.signs box27686_24_gram275_run0 0 0 1 10 (174315018758163) false = box27686_24_gram275_left := by decide +kernel

private def box27686_24_gram275_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram275_run0 0 0 1 10 (174315018758163) true).map Grid.toRows)
private def box27686_24_gram275_right : Option (Grid 12) := box27686_24_gram275_rightRows.map Grid.ofRows
private theorem box27686_24_gram275_right_eq : splitChild? row27686Orientation.signs box27686_24_gram275_run0 0 0 1 10 (174315018758163) true = box27686_24_gram275_right := by decide +kernel

private def box27686_24_gram276_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram275_left.bind (run row27686Orientation.signs 32 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a05175a35371a351321075a32173907354a1a471537197403210))).map Grid.toRows)
private def box27686_24_gram276_run0 : Option (Grid 12) := box27686_24_gram276_run0Rows.map Grid.ofRows
private theorem box27686_24_gram276_run0_eq : (box27686_24_gram275_left.bind (run row27686Orientation.signs 32 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a05175a35371a351321075a32173907354a1a471537197403210)) = box27686_24_gram276_run0 := by decide +kernel

private def box27686_24_gram276_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram276_run0.bind (run row27686Orientation.signs 31 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a273))).map Grid.toRows)
private def box27686_24_gram276_run32 : Option (Grid 12) := box27686_24_gram276_run32Rows.map Grid.ofRows
private theorem box27686_24_gram276_run32_eq : (box27686_24_gram276_run0.bind (run row27686Orientation.signs 31 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a273)) = box27686_24_gram276_run32 := by decide +kernel

private theorem box27686_24_gram276_run : box27686_24_gram275_left.bind (run row27686Orientation.signs 63 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a05175a35371a351321075a32173907354a1a471537197403210) = box27686_24_gram276_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a05175a35371a351321075a32173907354a1a471537197403210 box27686_24_gram276_run0_eq (box27686_24_gram276_run32_eq)

private def box27686_24_gram276_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram276_run32 0 0 1 7 (-128525577849766) false).map Grid.toRows)
private def box27686_24_gram276_left : Option (Grid 12) := box27686_24_gram276_leftRows.map Grid.ofRows
private theorem box27686_24_gram276_left_eq : splitChild? row27686Orientation.signs box27686_24_gram276_run32 0 0 1 7 (-128525577849766) false = box27686_24_gram276_left := by decide +kernel

private def box27686_24_gram276_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram276_run32 0 0 1 7 (-128525577849766) true).map Grid.toRows)
private def box27686_24_gram276_right : Option (Grid 12) := box27686_24_gram276_rightRows.map Grid.ofRows
private theorem box27686_24_gram276_right_eq : splitChild? row27686Orientation.signs box27686_24_gram276_run32 0 0 1 7 (-128525577849766) true = box27686_24_gram276_right := by decide +kernel

private def box27686_24_gram277_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram276_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531))).map Grid.toRows)
private def box27686_24_gram277_run0 : Option (Grid 12) := box27686_24_gram277_run0Rows.map Grid.ofRows
private theorem box27686_24_gram277_run0_eq : (box27686_24_gram276_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531)) = box27686_24_gram277_run0 := by decide +kernel

private theorem box27686_24_gram277_run : box27686_24_gram276_left.bind (run row27686Orientation.signs 5 0xa751753171a5a1757531) = box27686_24_gram277_run0 :=
  box27686_24_gram277_run0_eq

def box27686_24_gram277 : Tree 12 := .close 5 0xa751753171a5a1757531
private theorem box27686_24_gram277_checked : box27686_24_gram277.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram276_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram277_run (by decide +kernel)

private def box27686_24_gram278_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram276_right.bind (run row27686Orientation.signs 32 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a0735371a341403132a0a940974087a38793a273a073907375a1a4714371a3517031403132a09740))).map Grid.toRows)
private def box27686_24_gram278_run0 : Option (Grid 12) := box27686_24_gram278_run0Rows.map Grid.ofRows
private theorem box27686_24_gram278_run0_eq : (box27686_24_gram276_right.bind (run row27686Orientation.signs 32 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a0735371a341403132a0a940974087a38793a273a073907375a1a4714371a3517031403132a09740)) = box27686_24_gram278_run0 := by decide +kernel

private def box27686_24_gram278_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram278_run0.bind (run row27686Orientation.signs 21 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173))).map Grid.toRows)
private def box27686_24_gram278_run32 : Option (Grid 12) := box27686_24_gram278_run32Rows.map Grid.ofRows
private theorem box27686_24_gram278_run32_eq : (box27686_24_gram278_run0.bind (run row27686Orientation.signs 21 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173)) = box27686_24_gram278_run32 := by decide +kernel

private theorem box27686_24_gram278_run : box27686_24_gram276_right.bind (run row27686Orientation.signs 53 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a0735371a341403132a0a940974087a38793a273a073907375a1a4714371a3517031403132a09740) = box27686_24_gram278_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a0735371a341403132a0a940974087a38793a273a073907375a1a4714371a3517031403132a09740 box27686_24_gram278_run0_eq (box27686_24_gram278_run32_eq)

def box27686_24_gram278 : Tree 12 := .close 53 0xa152215052b6b265b2a3b573a2735273ba81b78132a0b7a8b398b19875a38793b193ba839873a2739173537132a09740b3a8b39887a375a381a390a3a9839873a273a0735371a341403132a0a940974087a38793a273a073907375a1a4714371a3517031403132a09740
private theorem box27686_24_gram278_checked : box27686_24_gram278.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram276_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram278_run (by decide +kernel)

def box27686_24_gram276 : Tree 12 := .split 63 0x437575a3a27390735371a351a0515031403132a09740437575a370a3a2735371a351a0515031403132a0437575a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a051503132a075a3a2735371a35132a075a3a2735371a351a05175a35371a351321075a32173907354a1a471537197403210 1 7 (-128525577849766) box27686_24_gram277 box27686_24_gram278
private theorem box27686_24_gram276_checked : box27686_24_gram276.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram275_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram276_run box27686_24_gram276_left_eq box27686_24_gram276_right_eq box27686_24_gram277_checked box27686_24_gram278_checked

private def box27686_24_gram279_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram275_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram279_run0 : Option (Grid 12) := box27686_24_gram279_run0Rows.map Grid.ofRows
private theorem box27686_24_gram279_run0_eq : (box27686_24_gram275_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram279_run0 := by decide +kernel

private theorem box27686_24_gram279_run : box27686_24_gram275_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram279_run0 :=
  box27686_24_gram279_run0_eq

def box27686_24_gram279 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram279_checked : box27686_24_gram279.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram275_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram279_run (by decide +kernel)

def box27686_24_gram275 : Tree 12 := .split 3 0x507375317031 1 10 (174315018758163) box27686_24_gram276 box27686_24_gram279
private theorem box27686_24_gram275_checked : box27686_24_gram275.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram269_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram275_run box27686_24_gram275_left_eq box27686_24_gram275_right_eq box27686_24_gram276_checked box27686_24_gram279_checked

def box27686_24_gram269 : Tree 12 := .split 15 0x9840849398408493847198a381a380a3a341a94084a787a1a47143719741 3 7 (7441374756564) box27686_24_gram270 box27686_24_gram275
private theorem box27686_24_gram269_checked : box27686_24_gram269.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram267_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram269_run box27686_24_gram269_left_eq box27686_24_gram269_right_eq box27686_24_gram270_checked box27686_24_gram275_checked

def box27686_24_gram267 : Tree 12 := .split 3 0xa03187a375a3 1 7 (-139554158969716) box27686_24_gram268 box27686_24_gram269
private theorem box27686_24_gram267_checked : box27686_24_gram267.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram266_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram267_run box27686_24_gram267_left_eq box27686_24_gram267_right_eq box27686_24_gram268_checked box27686_24_gram269_checked

private def box27686_24_gram280_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram266_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_24_gram280_run0 : Option (Grid 12) := box27686_24_gram280_run0Rows.map Grid.ofRows
private theorem box27686_24_gram280_run0_eq : (box27686_24_gram266_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_24_gram280_run0 := by decide +kernel

private theorem box27686_24_gram280_run : box27686_24_gram266_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_24_gram280_run0 :=
  box27686_24_gram280_run0_eq

def box27686_24_gram280 : Tree 12 := .close 1 0xa031
private theorem box27686_24_gram280_checked : box27686_24_gram280.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram266_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram280_run (by decide +kernel)

def box27686_24_gram266 : Tree 12 := .split 1 0x9173 1 10 (185678623163833) box27686_24_gram267 box27686_24_gram280
private theorem box27686_24_gram266_checked : box27686_24_gram266.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram252_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram266_run box27686_24_gram266_left_eq box27686_24_gram266_right_eq box27686_24_gram267_checked box27686_24_gram280_checked

def box27686_24_gram252 : Tree 12 := .split 2 0x43755471 3 7 (-4380063903354) box27686_24_gram253 box27686_24_gram266
private theorem box27686_24_gram252_checked : box27686_24_gram252.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram250_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram252_run box27686_24_gram252_left_eq box27686_24_gram252_right_eq box27686_24_gram253_checked box27686_24_gram266_checked

def box27686_24_gram250 : Tree 12 := .split 3 0x75a3a351a931 1 7 (-161611321209616) box27686_24_gram251 box27686_24_gram252
theorem box27686_24_gram250_checked : box27686_24_gram250.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram156_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram250_run box27686_24_gram250_left_eq box27686_24_gram250_right_eq box27686_24_gram251_checked box27686_24_gram252_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
