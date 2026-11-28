module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23860Box14.Bounds

/-! # Gram checks for row 23860 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23860_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram7_right.bind (run row23860Orientation.signs 2 0x845154b1))).map Grid.toRows)
private def box23860_14_gram31_run0 : Option (Grid 12) := box23860_14_gram31_run0Rows.map Grid.ofRows
private theorem box23860_14_gram31_run0_eq : (box23860_14_gram7_right.bind (run row23860Orientation.signs 2 0x845154b1)) = box23860_14_gram31_run0 := by decide +kernel

private theorem box23860_14_gram31_run : box23860_14_gram7_right.bind (run row23860Orientation.signs 2 0x845154b1) = box23860_14_gram31_run0 :=
  box23860_14_gram31_run0_eq

private def box23860_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram31_run0 0 0 0 5 (186007432649512) false).map Grid.toRows)
private def box23860_14_gram31_left : Option (Grid 12) := box23860_14_gram31_leftRows.map Grid.ofRows
private theorem box23860_14_gram31_left_eq : splitChild? row23860Orientation.signs box23860_14_gram31_run0 0 0 0 5 (186007432649512) false = box23860_14_gram31_left := by decide +kernel

private def box23860_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram31_run0 0 0 0 5 (186007432649512) true).map Grid.toRows)
private def box23860_14_gram31_right : Option (Grid 12) := box23860_14_gram31_rightRows.map Grid.ofRows
private theorem box23860_14_gram31_right_eq : splitChild? row23860Orientation.signs box23860_14_gram31_run0 0 0 0 5 (186007432649512) true = box23860_14_gram31_right := by decide +kernel

private def box23860_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram31_left.bind (run row23860Orientation.signs 4 0x6052215065405310))).map Grid.toRows)
private def box23860_14_gram32_run0 : Option (Grid 12) := box23860_14_gram32_run0Rows.map Grid.ofRows
private theorem box23860_14_gram32_run0_eq : (box23860_14_gram31_left.bind (run row23860Orientation.signs 4 0x6052215065405310)) = box23860_14_gram32_run0 := by decide +kernel

private theorem box23860_14_gram32_run : box23860_14_gram31_left.bind (run row23860Orientation.signs 4 0x6052215065405310) = box23860_14_gram32_run0 :=
  box23860_14_gram32_run0_eq

private def box23860_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram32_run0 0 0 1 11 (102264373771161) false).map Grid.toRows)
private def box23860_14_gram32_left : Option (Grid 12) := box23860_14_gram32_leftRows.map Grid.ofRows
private theorem box23860_14_gram32_left_eq : splitChild? row23860Orientation.signs box23860_14_gram32_run0 0 0 1 11 (102264373771161) false = box23860_14_gram32_left := by decide +kernel

private def box23860_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram32_run0 0 0 1 11 (102264373771161) true).map Grid.toRows)
private def box23860_14_gram32_right : Option (Grid 12) := box23860_14_gram32_rightRows.map Grid.ofRows
private theorem box23860_14_gram32_right_eq : splitChild? row23860Orientation.signs box23860_14_gram32_run0 0 0 1 11 (102264373771161) true = box23860_14_gram32_right := by decide +kernel

private def box23860_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram32_left.bind (run row23860Orientation.signs 13 0x73857532946095b6405164b0b96061b5738584b154b1b0513210))).map Grid.toRows)
private def box23860_14_gram33_run0 : Option (Grid 12) := box23860_14_gram33_run0Rows.map Grid.ofRows
private theorem box23860_14_gram33_run0_eq : (box23860_14_gram32_left.bind (run row23860Orientation.signs 13 0x73857532946095b6405164b0b96061b5738584b154b1b0513210)) = box23860_14_gram33_run0 := by decide +kernel

private theorem box23860_14_gram33_run : box23860_14_gram32_left.bind (run row23860Orientation.signs 13 0x73857532946095b6405164b0b96061b5738584b154b1b0513210) = box23860_14_gram33_run0 :=
  box23860_14_gram33_run0_eq

private def box23860_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram33_run0 0 0 0 5 (175731822754014) false).map Grid.toRows)
private def box23860_14_gram33_left : Option (Grid 12) := box23860_14_gram33_leftRows.map Grid.ofRows
private theorem box23860_14_gram33_left_eq : splitChild? row23860Orientation.signs box23860_14_gram33_run0 0 0 0 5 (175731822754014) false = box23860_14_gram33_left := by decide +kernel

private def box23860_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram33_run0 0 0 0 5 (175731822754014) true).map Grid.toRows)
private def box23860_14_gram33_right : Option (Grid 12) := box23860_14_gram33_rightRows.map Grid.ofRows
private theorem box23860_14_gram33_right_eq : splitChild? row23860Orientation.signs box23860_14_gram33_run0 0 0 0 5 (175731822754014) true = box23860_14_gram33_right := by decide +kernel

private def box23860_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram33_left.bind (run row23860Orientation.signs 32 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b497a4975342537153605275324251654194b064b061b0b96095608430213074203210738580b442537053605275324351b0514051325021509540654095305310))).map Grid.toRows)
private def box23860_14_gram34_run0 : Option (Grid 12) := box23860_14_gram34_run0Rows.map Grid.ofRows
private theorem box23860_14_gram34_run0_eq : (box23860_14_gram33_left.bind (run row23860Orientation.signs 32 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b497a4975342537153605275324251654194b064b061b0b96095608430213074203210738580b442537053605275324351b0514051325021509540654095305310)) = box23860_14_gram34_run0 := by decide +kernel

private def box23860_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram34_run0.bind (run row23860Orientation.signs 22 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b4))).map Grid.toRows)
private def box23860_14_gram34_run32 : Option (Grid 12) := box23860_14_gram34_run32Rows.map Grid.ofRows
private theorem box23860_14_gram34_run32_eq : (box23860_14_gram34_run0.bind (run row23860Orientation.signs 22 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b4)) = box23860_14_gram34_run32 := by decide +kernel

private theorem box23860_14_gram34_run : box23860_14_gram33_left.bind (run row23860Orientation.signs 54 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b497a4975342537153605275324251654194b064b061b0b96095608430213074203210738580b442537053605275324351b0514051325021509540654095305310) = box23860_14_gram34_run32 :=
  run_from_eq row23860Orientation.signs 32 22 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b497a4975342537153605275324251654194b064b061b0b96095608430213074203210738580b442537053605275324351b0514051325021509540654095305310 box23860_14_gram34_run0_eq (box23860_14_gram34_run32_eq)

def box23860_14_gram34 : Tree 12 := .close 54 0x539795767395738597a4975395437642753285b14251762161b094608130213074207120321074a994a780b497a4975342537153605275324251654194b064b061b0b96095608430213074203210738580b442537053605275324351b0514051325021509540654095305310
private theorem box23860_14_gram34_checked : box23860_14_gram34.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram33_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram34_run (by decide +kernel)

private def box23860_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram33_right.bind (run row23860Orientation.signs 32 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385a1b480b47532ba407385a0727532843073857053a543a24375327385a5b4a394ba64825342536352753294b064b061b0b9603210b3514351b051405121505310))).map Grid.toRows)
private def box23860_14_gram35_run0 : Option (Grid 12) := box23860_14_gram35_run0Rows.map Grid.ofRows
private theorem box23860_14_gram35_run0_eq : (box23860_14_gram33_right.bind (run row23860Orientation.signs 32 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385a1b480b47532ba407385a0727532843073857053a543a24375327385a5b4a394ba64825342536352753294b064b061b0b9603210b3514351b051405121505310)) = box23860_14_gram35_run0 := by decide +kernel

private def box23860_14_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram35_run0.bind (run row23860Orientation.signs 30 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385))).map Grid.toRows)
private def box23860_14_gram35_run32 : Option (Grid 12) := box23860_14_gram35_run32Rows.map Grid.ofRows
private theorem box23860_14_gram35_run32_eq : (box23860_14_gram35_run0.bind (run row23860Orientation.signs 30 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385)) = box23860_14_gram35_run32 := by decide +kernel

private theorem box23860_14_gram35_run : box23860_14_gram33_right.bind (run row23860Orientation.signs 62 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385a1b480b47532ba407385a0727532843073857053a543a24375327385a5b4a394ba64825342536352753294b064b061b0b9603210b3514351b051405121505310) = box23860_14_gram35_run32 :=
  run_from_eq row23860Orientation.signs 32 30 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385a1b480b47532ba407385a0727532843073857053a543a24375327385a5b4a394ba64825342536352753294b064b061b0b9603210b3514351b051405121505310 box23860_14_gram35_run0_eq (box23860_14_gram35_run32_eq)

def box23860_14_gram35 : Tree 12 := .close 62 0xa875a864a693a863a543863286b1a69084306130a3b963a943a9a396a375a543a372a0727532a690ba40a640a540a340a240a0b973857532a0b17385a1b480b47532ba407385a0727532843073857053a543a24375327385a5b4a394ba64825342536352753294b064b061b0b9603210b3514351b051405121505310
private theorem box23860_14_gram35_checked : box23860_14_gram35.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram33_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram35_run (by decide +kernel)

def box23860_14_gram33 : Tree 12 := .split 13 0x73857532946095b6405164b0b96061b5738584b154b1b0513210 0 5 (175731822754014) box23860_14_gram34 box23860_14_gram35
private theorem box23860_14_gram33_checked : box23860_14_gram33.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram33_run box23860_14_gram33_left_eq box23860_14_gram33_right_eq box23860_14_gram34_checked box23860_14_gram35_checked

private def box23860_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram32_right.bind (run row23860Orientation.signs 12 0x946095b67385ba64605264b0b9606540405161b554b1b051))).map Grid.toRows)
private def box23860_14_gram36_run0 : Option (Grid 12) := box23860_14_gram36_run0Rows.map Grid.ofRows
private theorem box23860_14_gram36_run0_eq : (box23860_14_gram32_right.bind (run row23860Orientation.signs 12 0x946095b67385ba64605264b0b9606540405161b554b1b051)) = box23860_14_gram36_run0 := by decide +kernel

private theorem box23860_14_gram36_run : box23860_14_gram32_right.bind (run row23860Orientation.signs 12 0x946095b67385ba64605264b0b9606540405161b554b1b051) = box23860_14_gram36_run0 :=
  box23860_14_gram36_run0_eq

private def box23860_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram36_run0 0 0 0 5 (175731822754014) false).map Grid.toRows)
private def box23860_14_gram36_left : Option (Grid 12) := box23860_14_gram36_leftRows.map Grid.ofRows
private theorem box23860_14_gram36_left_eq : splitChild? row23860Orientation.signs box23860_14_gram36_run0 0 0 0 5 (175731822754014) false = box23860_14_gram36_left := by decide +kernel

private def box23860_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram36_run0 0 0 0 5 (175731822754014) true).map Grid.toRows)
private def box23860_14_gram36_right : Option (Grid 12) := box23860_14_gram36_rightRows.map Grid.ofRows
private theorem box23860_14_gram36_right_eq : splitChild? row23860Orientation.signs box23860_14_gram36_run0 0 0 0 5 (175731822754014) true = box23860_14_gram36_right := by decide +kernel

private def box23860_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram36_left.bind (run row23860Orientation.signs 21 0x74a994a797a497537532956094607420738595b3705360527532b3514251405132502150954065405310))).map Grid.toRows)
private def box23860_14_gram37_run0 : Option (Grid 12) := box23860_14_gram37_run0Rows.map Grid.ofRows
private theorem box23860_14_gram37_run0_eq : (box23860_14_gram36_left.bind (run row23860Orientation.signs 21 0x74a994a797a497537532956094607420738595b3705360527532b3514251405132502150954065405310)) = box23860_14_gram37_run0 := by decide +kernel

private theorem box23860_14_gram37_run : box23860_14_gram36_left.bind (run row23860Orientation.signs 21 0x74a994a797a497537532956094607420738595b3705360527532b3514251405132502150954065405310) = box23860_14_gram37_run0 :=
  box23860_14_gram37_run0_eq

def box23860_14_gram37 : Tree 12 := .close 21 0x74a994a797a497537532956094607420738595b3705360527532b3514251405132502150954065405310
private theorem box23860_14_gram37_checked : box23860_14_gram37.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram37_run (by decide +kernel)

private def box23860_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram36_right.bind (run row23860Orientation.signs 32 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260742095b67385a375a39495b342537053a54360527532654194b064b061b0b960426032107385a5b4a39460527532b3514351b051405132502150954065405310))).map Grid.toRows)
private def box23860_14_gram38_run0 : Option (Grid 12) := box23860_14_gram38_run0Rows.map Grid.ofRows
private theorem box23860_14_gram38_run0_eq : (box23860_14_gram36_right.bind (run row23860Orientation.signs 32 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260742095b67385a375a39495b342537053a54360527532654194b064b061b0b960426032107385a5b4a39460527532b3514351b051405132502150954065405310)) = box23860_14_gram38_run0 := by decide +kernel

private def box23860_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram38_run0.bind (run row23860Orientation.signs 32 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260))).map Grid.toRows)
private def box23860_14_gram38_run32 : Option (Grid 12) := box23860_14_gram38_run32Rows.map Grid.ofRows
private theorem box23860_14_gram38_run32_eq : (box23860_14_gram38_run0.bind (run row23860Orientation.signs 32 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260)) = box23860_14_gram38_run32 := by decide +kernel

private theorem box23860_14_gram38_run : box23860_14_gram36_right.bind (run row23860Orientation.signs 64 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260742095b67385a375a39495b342537053a54360527532654194b064b061b0b960426032107385a5b4a39460527532b3514351b051405132502150954065405310) = box23860_14_gram38_run32 :=
  run_from_eq row23860Orientation.signs 32 32 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260742095b67385a375a39495b342537053a54360527532654194b064b061b0b960426032107385a5b4a39460527532b3514351b051405132502150954065405310 box23860_14_gram38_run0_eq (box23860_14_gram38_run32_eq)

def box23860_14_gram38 : Tree 12 := .close 64 0x943043a994a7a37597a490a49753a5439543a07275329460742074a943a994a795b6a3957385a37597a49753a543a24360527532654194b061b0b96094604260742095b67385a375a39495b342537053a54360527532654194b064b061b0b960426032107385a5b4a39460527532b3514351b051405132502150954065405310
private theorem box23860_14_gram38_checked : box23860_14_gram38.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram38_run (by decide +kernel)

def box23860_14_gram36 : Tree 12 := .split 12 0x946095b67385ba64605264b0b9606540405161b554b1b051 0 5 (175731822754014) box23860_14_gram37 box23860_14_gram38
private theorem box23860_14_gram36_checked : box23860_14_gram36.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram36_run box23860_14_gram36_left_eq box23860_14_gram36_right_eq box23860_14_gram37_checked box23860_14_gram38_checked

def box23860_14_gram32 : Tree 12 := .split 4 0x6052215065405310 1 11 (102264373771161) box23860_14_gram33 box23860_14_gram36
private theorem box23860_14_gram32_checked : box23860_14_gram32.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram32_run box23860_14_gram32_left_eq box23860_14_gram32_right_eq box23860_14_gram33_checked box23860_14_gram36_checked

private theorem box23860_14_gram39_run : box23860_14_gram31_right.bind (run row23860Orientation.signs 0 0x0) = box23860_14_gram31_right :=
  run_from_zero row23860Orientation.signs 0 box23860_14_gram31_right

private def box23860_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram31_right 0 0 1 11 (102264373771161) false).map Grid.toRows)
private def box23860_14_gram39_left : Option (Grid 12) := box23860_14_gram39_leftRows.map Grid.ofRows
private theorem box23860_14_gram39_left_eq : splitChild? row23860Orientation.signs box23860_14_gram31_right 0 0 1 11 (102264373771161) false = box23860_14_gram39_left := by decide +kernel

private def box23860_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram31_right 0 0 1 11 (102264373771161) true).map Grid.toRows)
private def box23860_14_gram39_right : Option (Grid 12) := box23860_14_gram39_rightRows.map Grid.ofRows
private theorem box23860_14_gram39_right_eq : splitChild? row23860Orientation.signs box23860_14_gram31_right 0 0 1 11 (102264373771161) true = box23860_14_gram39_right := by decide +kernel

private def box23860_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram39_left.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_14_gram40_run0 : Option (Grid 12) := box23860_14_gram40_run0Rows.map Grid.ofRows
private theorem box23860_14_gram40_run0_eq : (box23860_14_gram39_left.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_14_gram40_run0 := by decide +kernel

private theorem box23860_14_gram40_run : box23860_14_gram39_left.bind (run row23860Orientation.signs 1 0x54b1) = box23860_14_gram40_run0 :=
  box23860_14_gram40_run0_eq

private def box23860_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram40_run0 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram40_left : Option (Grid 12) := box23860_14_gram40_leftRows.map Grid.ofRows
private theorem box23860_14_gram40_left_eq : splitChild? row23860Orientation.signs box23860_14_gram40_run0 0 0 0 5 (196283042545010) false = box23860_14_gram40_left := by decide +kernel

private def box23860_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram40_run0 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram40_right : Option (Grid 12) := box23860_14_gram40_rightRows.map Grid.ofRows
private theorem box23860_14_gram40_right_eq : splitChild? row23860Orientation.signs box23860_14_gram40_run0 0 0 0 5 (196283042545010) true = box23860_14_gram40_right := by decide +kernel

private def box23860_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram40_left.bind (run row23860Orientation.signs 20 0xa072a243a541a3944253705394b0b96032107385a143605270324351b05140512150654095305310))).map Grid.toRows)
private def box23860_14_gram41_run0 : Option (Grid 12) := box23860_14_gram41_run0Rows.map Grid.ofRows
private theorem box23860_14_gram41_run0_eq : (box23860_14_gram40_left.bind (run row23860Orientation.signs 20 0xa072a243a541a3944253705394b0b96032107385a143605270324351b05140512150654095305310)) = box23860_14_gram41_run0 := by decide +kernel

private theorem box23860_14_gram41_run : box23860_14_gram40_left.bind (run row23860Orientation.signs 20 0xa072a243a541a3944253705394b0b96032107385a143605270324351b05140512150654095305310) = box23860_14_gram41_run0 :=
  box23860_14_gram41_run0_eq

private def box23860_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram41_run0 0 0 1 11 (96470247178419) false).map Grid.toRows)
private def box23860_14_gram41_left : Option (Grid 12) := box23860_14_gram41_leftRows.map Grid.ofRows
private theorem box23860_14_gram41_left_eq : splitChild? row23860Orientation.signs box23860_14_gram41_run0 0 0 1 11 (96470247178419) false = box23860_14_gram41_left := by decide +kernel

private def box23860_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram41_run0 0 0 1 11 (96470247178419) true).map Grid.toRows)
private def box23860_14_gram41_right : Option (Grid 12) := box23860_14_gram41_rightRows.map Grid.ofRows
private theorem box23860_14_gram41_right_eq : splitChild? row23860Orientation.signs box23860_14_gram41_run0 0 0 1 11 (96470247178419) true = box23860_14_gram41_right := by decide +kernel

private def box23860_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram41_left.bind (run row23860Orientation.signs 32 0x53979587738597a4753274a994a797a498b397533240742074a9738597a4975342539543753243514051953194b091b0b96032407420b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_14_gram42_run0 : Option (Grid 12) := box23860_14_gram42_run0Rows.map Grid.ofRows
private theorem box23860_14_gram42_run0_eq : (box23860_14_gram41_left.bind (run row23860Orientation.signs 32 0x53979587738597a4753274a994a797a498b397533240742074a9738597a4975342539543753243514051953194b091b0b96032407420b3107385425385b154b1b051)) = box23860_14_gram42_run0 := by decide +kernel

private def box23860_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram42_run0.bind (run row23860Orientation.signs 1 0x5397))).map Grid.toRows)
private def box23860_14_gram42_run32 : Option (Grid 12) := box23860_14_gram42_run32Rows.map Grid.ofRows
private theorem box23860_14_gram42_run32_eq : (box23860_14_gram42_run0.bind (run row23860Orientation.signs 1 0x5397)) = box23860_14_gram42_run32 := by decide +kernel

private theorem box23860_14_gram42_run : box23860_14_gram41_left.bind (run row23860Orientation.signs 33 0x53979587738597a4753274a994a797a498b397533240742074a9738597a4975342539543753243514051953194b091b0b96032407420b3107385425385b154b1b051) = box23860_14_gram42_run32 :=
  run_from_eq row23860Orientation.signs 32 1 0x53979587738597a4753274a994a797a498b397533240742074a9738597a4975342539543753243514051953194b091b0b96032407420b3107385425385b154b1b051 box23860_14_gram42_run0_eq (box23860_14_gram42_run32_eq)

def box23860_14_gram42 : Tree 12 := .close 33 0x53979587738597a4753274a994a797a498b397533240742074a9738597a4975342539543753243514051953194b091b0b96032407420b3107385425385b154b1b051
private theorem box23860_14_gram42_checked : box23860_14_gram42.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram42_run (by decide +kernel)

private def box23860_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram41_right.bind (run row23860Orientation.signs 32 0x5397958797a573a597857385a5439543a532753294a03240a3b9a0b943a9a375a394a05498b34253a543a243a072753294b0ba403240a3957385a543a243753243514051954194b091b0b960b3107385425385b154b1b051))).map Grid.toRows)
private def box23860_14_gram43_run0 : Option (Grid 12) := box23860_14_gram43_run0Rows.map Grid.ofRows
private theorem box23860_14_gram43_run0_eq : (box23860_14_gram41_right.bind (run row23860Orientation.signs 32 0x5397958797a573a597857385a5439543a532753294a03240a3b9a0b943a9a375a394a05498b34253a543a243a072753294b0ba403240a3957385a543a243753243514051954194b091b0b960b3107385425385b154b1b051)) = box23860_14_gram43_run0 := by decide +kernel

private def box23860_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram43_run0.bind (run row23860Orientation.signs 12 0x5397958797a573a597857385a5439543a532753294a03240))).map Grid.toRows)
private def box23860_14_gram43_run32 : Option (Grid 12) := box23860_14_gram43_run32Rows.map Grid.ofRows
private theorem box23860_14_gram43_run32_eq : (box23860_14_gram43_run0.bind (run row23860Orientation.signs 12 0x5397958797a573a597857385a5439543a532753294a03240)) = box23860_14_gram43_run32 := by decide +kernel

private theorem box23860_14_gram43_run : box23860_14_gram41_right.bind (run row23860Orientation.signs 44 0x5397958797a573a597857385a5439543a532753294a03240a3b9a0b943a9a375a394a05498b34253a543a243a072753294b0ba403240a3957385a543a243753243514051954194b091b0b960b3107385425385b154b1b051) = box23860_14_gram43_run32 :=
  run_from_eq row23860Orientation.signs 32 12 0x5397958797a573a597857385a5439543a532753294a03240a3b9a0b943a9a375a394a05498b34253a543a243a072753294b0ba403240a3957385a543a243753243514051954194b091b0b960b3107385425385b154b1b051 box23860_14_gram43_run0_eq (box23860_14_gram43_run32_eq)

def box23860_14_gram43 : Tree 12 := .close 44 0x5397958797a573a597857385a5439543a532753294a03240a3b9a0b943a9a375a394a05498b34253a543a243a072753294b0ba403240a3957385a543a243753243514051954194b091b0b960b3107385425385b154b1b051
private theorem box23860_14_gram43_checked : box23860_14_gram43.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram43_run (by decide +kernel)

def box23860_14_gram41 : Tree 12 := .split 20 0xa072a243a541a3944253705394b0b96032107385a143605270324351b05140512150654095305310 1 11 (96470247178419) box23860_14_gram42 box23860_14_gram43
private theorem box23860_14_gram41_checked : box23860_14_gram41.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram40_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram41_run box23860_14_gram41_left_eq box23860_14_gram41_right_eq box23860_14_gram42_checked box23860_14_gram43_checked

private def box23860_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram40_right.bind (run row23860Orientation.signs 11 0xa394a541954194b091b0b960a1434351b05140515310))).map Grid.toRows)
private def box23860_14_gram44_run0 : Option (Grid 12) := box23860_14_gram44_run0Rows.map Grid.ofRows
private theorem box23860_14_gram44_run0_eq : (box23860_14_gram40_right.bind (run row23860Orientation.signs 11 0xa394a541954194b091b0b960a1434351b05140515310)) = box23860_14_gram44_run0 := by decide +kernel

private theorem box23860_14_gram44_run : box23860_14_gram40_right.bind (run row23860Orientation.signs 11 0xa394a541954194b091b0b960a1434351b05140515310) = box23860_14_gram44_run0 :=
  box23860_14_gram44_run0_eq

private def box23860_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram44_run0 0 0 1 11 (96470247178419) false).map Grid.toRows)
private def box23860_14_gram44_left : Option (Grid 12) := box23860_14_gram44_leftRows.map Grid.ofRows
private theorem box23860_14_gram44_left_eq : splitChild? row23860Orientation.signs box23860_14_gram44_run0 0 0 1 11 (96470247178419) false = box23860_14_gram44_left := by decide +kernel

private def box23860_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram44_run0 0 0 1 11 (96470247178419) true).map Grid.toRows)
private def box23860_14_gram44_right : Option (Grid 12) := box23860_14_gram44_rightRows.map Grid.ofRows
private theorem box23860_14_gram44_right_eq : splitChild? row23860Orientation.signs box23860_14_gram44_run0 0 0 1 11 (96470247178419) true = box23860_14_gram44_right := by decide +kernel

private def box23860_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram44_left.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a875a54394b0ba40a395a05498b3a543a395ba64a5439543a04343514051953194b064b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_14_gram45_run0 : Option (Grid 12) := box23860_14_gram45_run0Rows.map Grid.ofRows
private theorem box23860_14_gram45_run0_eq : (box23860_14_gram44_left.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a875a54394b0ba40a395a05498b3a543a395ba64a5439543a04343514051953194b064b0b96085b154b1b351b051)) = box23860_14_gram45_run0 := by decide +kernel

private theorem box23860_14_gram45_run : box23860_14_gram44_left.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a875a54394b0ba40a395a05498b3a543a395ba64a5439543a04343514051953194b064b0b96085b154b1b351b051) = box23860_14_gram45_run0 :=
  box23860_14_gram45_run0_eq

def box23860_14_gram45 : Tree 12 := .close 26 0x43a9a3b8a895a875a54394b0ba40a395a05498b3a543a395ba64a5439543a04343514051953194b064b0b96085b154b1b351b051
private theorem box23860_14_gram45_checked : box23860_14_gram45.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram44_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram45_run (by decide +kernel)

private def box23860_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram44_right.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a87598b3a543ba40a395a054a543a395a394ba64a5439543a04343514051953194b064b0b96085b154b1b351b051))).map Grid.toRows)
private def box23860_14_gram46_run0 : Option (Grid 12) := box23860_14_gram46_run0Rows.map Grid.ofRows
private theorem box23860_14_gram46_run0_eq : (box23860_14_gram44_right.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a87598b3a543ba40a395a054a543a395a394ba64a5439543a04343514051953194b064b0b96085b154b1b351b051)) = box23860_14_gram46_run0 := by decide +kernel

private theorem box23860_14_gram46_run : box23860_14_gram44_right.bind (run row23860Orientation.signs 26 0x43a9a3b8a895a87598b3a543ba40a395a054a543a395a394ba64a5439543a04343514051953194b064b0b96085b154b1b351b051) = box23860_14_gram46_run0 :=
  box23860_14_gram46_run0_eq

def box23860_14_gram46 : Tree 12 := .close 26 0x43a9a3b8a895a87598b3a543ba40a395a054a543a395a394ba64a5439543a04343514051953194b064b0b96085b154b1b351b051
private theorem box23860_14_gram46_checked : box23860_14_gram46.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram44_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram46_run (by decide +kernel)

def box23860_14_gram44 : Tree 12 := .split 11 0xa394a541954194b091b0b960a1434351b05140515310 1 11 (96470247178419) box23860_14_gram45 box23860_14_gram46
private theorem box23860_14_gram44_checked : box23860_14_gram44.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram40_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram44_run box23860_14_gram44_left_eq box23860_14_gram44_right_eq box23860_14_gram45_checked box23860_14_gram46_checked

def box23860_14_gram40 : Tree 12 := .split 1 0x54b1 0 5 (196283042545010) box23860_14_gram41 box23860_14_gram44
private theorem box23860_14_gram40_checked : box23860_14_gram40.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box23860_14_gram40_run box23860_14_gram40_left_eq box23860_14_gram40_right_eq box23860_14_gram41_checked box23860_14_gram44_checked

private def box23860_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram39_right.bind (run row23860Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box23860_14_gram47_run0 : Option (Grid 12) := box23860_14_gram47_run0Rows.map Grid.ofRows
private theorem box23860_14_gram47_run0_eq : (box23860_14_gram39_right.bind (run row23860Orientation.signs 1 0x54b1)) = box23860_14_gram47_run0 := by decide +kernel

private theorem box23860_14_gram47_run : box23860_14_gram39_right.bind (run row23860Orientation.signs 1 0x54b1) = box23860_14_gram47_run0 :=
  box23860_14_gram47_run0_eq

private def box23860_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram47_run0 0 0 0 5 (196283042545010) false).map Grid.toRows)
private def box23860_14_gram47_left : Option (Grid 12) := box23860_14_gram47_leftRows.map Grid.ofRows
private theorem box23860_14_gram47_left_eq : splitChild? row23860Orientation.signs box23860_14_gram47_run0 0 0 0 5 (196283042545010) false = box23860_14_gram47_left := by decide +kernel

private def box23860_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23860Orientation.signs box23860_14_gram47_run0 0 0 0 5 (196283042545010) true).map Grid.toRows)
private def box23860_14_gram47_right : Option (Grid 12) := box23860_14_gram47_rightRows.map Grid.ofRows
private theorem box23860_14_gram47_right_eq : splitChild? row23860Orientation.signs box23860_14_gram47_run0 0 0 0 5 (196283042545010) true = box23860_14_gram47_right := by decide +kernel

private def box23860_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a532a3b9ba90ba40a072a243a5b4a3944253705394b0b9603210738560527032b3514351b0514051215065405310))).map Grid.toRows)
private def box23860_14_gram48_run0 : Option (Grid 12) := box23860_14_gram48_run0Rows.map Grid.ofRows
private theorem box23860_14_gram48_run0_eq : (box23860_14_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a532a3b9ba90ba40a072a243a5b4a3944253705394b0b9603210738560527032b3514351b0514051215065405310)) = box23860_14_gram48_run0 := by decide +kernel

private theorem box23860_14_gram48_run : box23860_14_gram47_left.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a532a3b9ba90ba40a072a243a5b4a3944253705394b0b9603210738560527032b3514351b0514051215065405310) = box23860_14_gram48_run0 :=
  box23860_14_gram48_run0_eq

def box23860_14_gram48 : Tree 12 := .close 27 0x43a9a3b8a875a543a532a3b9ba90ba40a072a243a5b4a3944253705394b0b9603210738560527032b3514351b0514051215065405310
private theorem box23860_14_gram48_checked : box23860_14_gram48.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box23860_14_gram48_run (by decide +kernel)

private def box23860_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23860_14_gram47_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a3b9ba40a043a0b1a1b0ba40a072a24370323210a3944253215394b0b96032107385b3514351b051405121505310))).map Grid.toRows)
private def box23860_14_gram49_run0 : Option (Grid 12) := box23860_14_gram49_run0Rows.map Grid.ofRows
private theorem box23860_14_gram49_run0_eq : (box23860_14_gram47_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a3b9ba40a043a0b1a1b0ba40a072a24370323210a3944253215394b0b96032107385b3514351b051405121505310)) = box23860_14_gram49_run0 := by decide +kernel

private theorem box23860_14_gram49_run : box23860_14_gram47_right.bind (run row23860Orientation.signs 27 0x43a9a3b8a875a543a3b9ba40a043a0b1a1b0ba40a072a24370323210a3944253215394b0b96032107385b3514351b051405121505310) = box23860_14_gram49_run0 :=
  box23860_14_gram49_run0_eq

def box23860_14_gram49 : Tree 12 := .close 27 0x43a9a3b8a875a543a3b9ba40a043a0b1a1b0ba40a072a24370323210a3944253215394b0b96032107385b3514351b051405121505310
private theorem box23860_14_gram49_checked : box23860_14_gram49.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram47_right = true :=
  Tree.checkToFrom_close_eq box23860_14_gram49_run (by decide +kernel)

def box23860_14_gram47 : Tree 12 := .split 1 0x54b1 0 5 (196283042545010) box23860_14_gram48 box23860_14_gram49
private theorem box23860_14_gram47_checked : box23860_14_gram47.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram39_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram47_run box23860_14_gram47_left_eq box23860_14_gram47_right_eq box23860_14_gram48_checked box23860_14_gram49_checked

def box23860_14_gram39 : Tree 12 := .split 0 0x0 1 11 (102264373771161) box23860_14_gram40 box23860_14_gram47
private theorem box23860_14_gram39_checked : box23860_14_gram39.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram39_run box23860_14_gram39_left_eq box23860_14_gram39_right_eq box23860_14_gram40_checked box23860_14_gram47_checked

def box23860_14_gram31 : Tree 12 := .split 2 0x845154b1 0 5 (186007432649512) box23860_14_gram32 box23860_14_gram39
theorem box23860_14_gram31_checked : box23860_14_gram31.checkToFrom row23860Orientation.signs (fun _ => false) box23860_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box23860_14_gram31_run box23860_14_gram31_left_eq box23860_14_gram31_right_eq box23860_14_gram32_checked box23860_14_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
