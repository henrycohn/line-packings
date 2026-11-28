module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30485Box14.Bounds

/-! # Gram checks for row 30485 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30485_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061))).map Grid.toRows)
private def box30485_14_gram32_run0 : Option (Grid 12) := box30485_14_gram32_run0Rows.map Grid.ofRows
private theorem box30485_14_gram32_run0_eq : (box30485_14_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061)) = box30485_14_gram32_run0 := by decide +kernel

private theorem box30485_14_gram32_run : box30485_14_gram0_right.bind (run row30485Orientation.signs 2 0x76a55061) = box30485_14_gram32_run0 :=
  box30485_14_gram32_run0_eq

private def box30485_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram32_run0 0 0 4 5 (81949929364375) false).map Grid.toRows)
private def box30485_14_gram32_left : Option (Grid 12) := box30485_14_gram32_leftRows.map Grid.ofRows
private theorem box30485_14_gram32_left_eq : splitChild? row30485Orientation.signs box30485_14_gram32_run0 0 0 4 5 (81949929364375) false = box30485_14_gram32_left := by decide +kernel

private def box30485_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram32_run0 0 0 4 5 (81949929364375) true).map Grid.toRows)
private def box30485_14_gram32_right : Option (Grid 12) := box30485_14_gram32_rightRows.map Grid.ofRows
private theorem box30485_14_gram32_right_eq : splitChild? row30485Orientation.signs box30485_14_gram32_run0 0 0 4 5 (81949929364375) true = box30485_14_gram32_right := by decide +kernel

private def box30485_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram32_left.bind (run row30485Orientation.signs 1 0x5086))).map Grid.toRows)
private def box30485_14_gram33_run0 : Option (Grid 12) := box30485_14_gram33_run0Rows.map Grid.ofRows
private theorem box30485_14_gram33_run0_eq : (box30485_14_gram32_left.bind (run row30485Orientation.signs 1 0x5086)) = box30485_14_gram33_run0 := by decide +kernel

private theorem box30485_14_gram33_run : box30485_14_gram32_left.bind (run row30485Orientation.signs 1 0x5086) = box30485_14_gram33_run0 :=
  box30485_14_gram33_run0_eq

private def box30485_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram33_run0 0 0 4 5 (55364145811542) false).map Grid.toRows)
private def box30485_14_gram33_left : Option (Grid 12) := box30485_14_gram33_leftRows.map Grid.ofRows
private theorem box30485_14_gram33_left_eq : splitChild? row30485Orientation.signs box30485_14_gram33_run0 0 0 4 5 (55364145811542) false = box30485_14_gram33_left := by decide +kernel

private def box30485_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram33_run0 0 0 4 5 (55364145811542) true).map Grid.toRows)
private def box30485_14_gram33_right : Option (Grid 12) := box30485_14_gram33_rightRows.map Grid.ofRows
private theorem box30485_14_gram33_right_eq : splitChild? row30485Orientation.signs box30485_14_gram33_run0 0 0 4 5 (55364145811542) true = box30485_14_gram33_right := by decide +kernel

private def box30485_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram33_left.bind (run row30485Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box30485_14_gram34_run0 : Option (Grid 12) := box30485_14_gram34_run0Rows.map Grid.ofRows
private theorem box30485_14_gram34_run0_eq : (box30485_14_gram33_left.bind (run row30485Orientation.signs 1 0x65a4)) = box30485_14_gram34_run0 := by decide +kernel

private theorem box30485_14_gram34_run : box30485_14_gram33_left.bind (run row30485Orientation.signs 1 0x65a4) = box30485_14_gram34_run0 :=
  box30485_14_gram34_run0_eq

private def box30485_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram34_run0 0 0 5 6 (132903406594548) false).map Grid.toRows)
private def box30485_14_gram34_left : Option (Grid 12) := box30485_14_gram34_leftRows.map Grid.ofRows
private theorem box30485_14_gram34_left_eq : splitChild? row30485Orientation.signs box30485_14_gram34_run0 0 0 5 6 (132903406594548) false = box30485_14_gram34_left := by decide +kernel

private def box30485_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram34_run0 0 0 5 6 (132903406594548) true).map Grid.toRows)
private def box30485_14_gram34_right : Option (Grid 12) := box30485_14_gram34_rightRows.map Grid.ofRows
private theorem box30485_14_gram34_right_eq : splitChild? row30485Orientation.signs box30485_14_gram34_run0 0 0 5 6 (132903406594548) true = box30485_14_gram34_right := by decide +kernel

private def box30485_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram34_left.bind (run row30485Orientation.signs 2 0xb762b265))).map Grid.toRows)
private def box30485_14_gram35_run0 : Option (Grid 12) := box30485_14_gram35_run0Rows.map Grid.ofRows
private theorem box30485_14_gram35_run0_eq : (box30485_14_gram34_left.bind (run row30485Orientation.signs 2 0xb762b265)) = box30485_14_gram35_run0 := by decide +kernel

private theorem box30485_14_gram35_run : box30485_14_gram34_left.bind (run row30485Orientation.signs 2 0xb762b265) = box30485_14_gram35_run0 :=
  box30485_14_gram35_run0_eq

private def box30485_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram35_run0 0 0 4 5 (42071254035126) false).map Grid.toRows)
private def box30485_14_gram35_left : Option (Grid 12) := box30485_14_gram35_leftRows.map Grid.ofRows
private theorem box30485_14_gram35_left_eq : splitChild? row30485Orientation.signs box30485_14_gram35_run0 0 0 4 5 (42071254035126) false = box30485_14_gram35_left := by decide +kernel

private def box30485_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram35_run0 0 0 4 5 (42071254035126) true).map Grid.toRows)
private def box30485_14_gram35_right : Option (Grid 12) := box30485_14_gram35_rightRows.map Grid.ofRows
private theorem box30485_14_gram35_right_eq : splitChild? row30485Orientation.signs box30485_14_gram35_run0 0 0 4 5 (42071254035126) true = box30485_14_gram35_right := by decide +kernel

private def box30485_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram35_left.bind (run row30485Orientation.signs 23 0xb2949274b254b492749292b642b696b5b475b794b29495749274754295ba95b692b642b6b465a56496549254b452))).map Grid.toRows)
private def box30485_14_gram36_run0 : Option (Grid 12) := box30485_14_gram36_run0Rows.map Grid.ofRows
private theorem box30485_14_gram36_run0_eq : (box30485_14_gram35_left.bind (run row30485Orientation.signs 23 0xb2949274b254b492749292b642b696b5b475b794b29495749274754295ba95b692b642b6b465a56496549254b452)) = box30485_14_gram36_run0 := by decide +kernel

private theorem box30485_14_gram36_run : box30485_14_gram35_left.bind (run row30485Orientation.signs 23 0xb2949274b254b492749292b642b696b5b475b794b29495749274754295ba95b692b642b6b465a56496549254b452) = box30485_14_gram36_run0 :=
  box30485_14_gram36_run0_eq

def box30485_14_gram36 : Tree 12 := .close 23 0xb2949274b254b492749292b642b696b5b475b794b29495749274754295ba95b692b642b6b465a56496549254b452
private theorem box30485_14_gram36_checked : box30485_14_gram36.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box30485_14_gram36_run (by decide +kernel)

private def box30485_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram35_right.bind (run row30485Orientation.signs 18 0xb497b742b497b742b497b742408295bab49795b6b7a5b4a5b4659274a564965476549254))).map Grid.toRows)
private def box30485_14_gram37_run0 : Option (Grid 12) := box30485_14_gram37_run0Rows.map Grid.ofRows
private theorem box30485_14_gram37_run0_eq : (box30485_14_gram35_right.bind (run row30485Orientation.signs 18 0xb497b742b497b742b497b742408295bab49795b6b7a5b4a5b4659274a564965476549254)) = box30485_14_gram37_run0 := by decide +kernel

private theorem box30485_14_gram37_run : box30485_14_gram35_right.bind (run row30485Orientation.signs 18 0xb497b742b497b742b497b742408295bab49795b6b7a5b4a5b4659274a564965476549254) = box30485_14_gram37_run0 :=
  box30485_14_gram37_run0_eq

private def box30485_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram37_run0 0 0 5 6 (121947066881232) false).map Grid.toRows)
private def box30485_14_gram37_left : Option (Grid 12) := box30485_14_gram37_leftRows.map Grid.ofRows
private theorem box30485_14_gram37_left_eq : splitChild? row30485Orientation.signs box30485_14_gram37_run0 0 0 5 6 (121947066881232) false = box30485_14_gram37_left := by decide +kernel

private def box30485_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram37_run0 0 0 5 6 (121947066881232) true).map Grid.toRows)
private def box30485_14_gram37_right : Option (Grid 12) := box30485_14_gram37_rightRows.map Grid.ofRows
private theorem box30485_14_gram37_right_eq : splitChild? row30485Orientation.signs box30485_14_gram37_run0 0 0 5 6 (121947066881232) true = box30485_14_gram37_right := by decide +kernel

private def box30485_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram37_left.bind (run row30485Orientation.signs 20 0x52b995b792b697b596b5b794b294957492749654b7429542754274b9b49792b642b6b465b265b742))).map Grid.toRows)
private def box30485_14_gram38_run0 : Option (Grid 12) := box30485_14_gram38_run0Rows.map Grid.ofRows
private theorem box30485_14_gram38_run0_eq : (box30485_14_gram37_left.bind (run row30485Orientation.signs 20 0x52b995b792b697b596b5b794b294957492749654b7429542754274b9b49792b642b6b465b265b742)) = box30485_14_gram38_run0 := by decide +kernel

private theorem box30485_14_gram38_run : box30485_14_gram37_left.bind (run row30485Orientation.signs 20 0x52b995b792b697b596b5b794b294957492749654b7429542754274b9b49792b642b6b465b265b742) = box30485_14_gram38_run0 :=
  box30485_14_gram38_run0_eq

def box30485_14_gram38 : Tree 12 := .close 20 0x52b995b792b697b596b5b794b294957492749654b7429542754274b9b49792b642b6b465b265b742
private theorem box30485_14_gram38_checked : box30485_14_gram38.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram37_left = true :=
  Tree.checkToFrom_close_eq box30485_14_gram38_run (by decide +kernel)

private def box30485_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram37_right.bind (run row30485Orientation.signs 24 0x62b5b29595a492a4a574a9b295b274927562765092baa2b9a29792b696b5b26542659574a56496547054756250625061))).map Grid.toRows)
private def box30485_14_gram39_run0 : Option (Grid 12) := box30485_14_gram39_run0Rows.map Grid.ofRows
private theorem box30485_14_gram39_run0_eq : (box30485_14_gram37_right.bind (run row30485Orientation.signs 24 0x62b5b29595a492a4a574a9b295b274927562765092baa2b9a29792b696b5b26542659574a56496547054756250625061)) = box30485_14_gram39_run0 := by decide +kernel

private theorem box30485_14_gram39_run : box30485_14_gram37_right.bind (run row30485Orientation.signs 24 0x62b5b29595a492a4a574a9b295b274927562765092baa2b9a29792b696b5b26542659574a56496547054756250625061) = box30485_14_gram39_run0 :=
  box30485_14_gram39_run0_eq

def box30485_14_gram39 : Tree 12 := .close 24 0x62b5b29595a492a4a574a9b295b274927562765092baa2b9a29792b696b5b26542659574a56496547054756250625061
private theorem box30485_14_gram39_checked : box30485_14_gram39.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram37_right = true :=
  Tree.checkToFrom_close_eq box30485_14_gram39_run (by decide +kernel)

def box30485_14_gram37 : Tree 12 := .split 18 0xb497b742b497b742b497b742408295bab49795b6b7a5b4a5b4659274a564965476549254 5 6 (121947066881232) box30485_14_gram38 box30485_14_gram39
private theorem box30485_14_gram37_checked : box30485_14_gram37.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram37_run box30485_14_gram37_left_eq box30485_14_gram37_right_eq box30485_14_gram38_checked box30485_14_gram39_checked

def box30485_14_gram35 : Tree 12 := .split 2 0xb762b265 4 5 (42071254035126) box30485_14_gram36 box30485_14_gram37
private theorem box30485_14_gram35_checked : box30485_14_gram35.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram35_run box30485_14_gram35_left_eq box30485_14_gram35_right_eq box30485_14_gram36_checked box30485_14_gram37_checked

private def box30485_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram34_right.bind (run row30485Orientation.signs 3 0x806260525061))).map Grid.toRows)
private def box30485_14_gram40_run0 : Option (Grid 12) := box30485_14_gram40_run0Rows.map Grid.ofRows
private theorem box30485_14_gram40_run0_eq : (box30485_14_gram34_right.bind (run row30485Orientation.signs 3 0x806260525061)) = box30485_14_gram40_run0 := by decide +kernel

private theorem box30485_14_gram40_run : box30485_14_gram34_right.bind (run row30485Orientation.signs 3 0x806260525061) = box30485_14_gram40_run0 :=
  box30485_14_gram40_run0_eq

def box30485_14_gram40 : Tree 12 := .close 3 0x806260525061
private theorem box30485_14_gram40_checked : box30485_14_gram40.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30485_14_gram40_run (by decide +kernel)

def box30485_14_gram34 : Tree 12 := .split 1 0x65a4 5 6 (132903406594548) box30485_14_gram35 box30485_14_gram40
private theorem box30485_14_gram34_checked : box30485_14_gram34.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram34_run box30485_14_gram34_left_eq box30485_14_gram34_right_eq box30485_14_gram35_checked box30485_14_gram40_checked

private def box30485_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram33_right.bind (run row30485Orientation.signs 10 0x91a4a154a2b5b7a5b26565a4a564965491544051))).map Grid.toRows)
private def box30485_14_gram41_run0 : Option (Grid 12) := box30485_14_gram41_run0Rows.map Grid.ofRows
private theorem box30485_14_gram41_run0_eq : (box30485_14_gram33_right.bind (run row30485Orientation.signs 10 0x91a4a154a2b5b7a5b26565a4a564965491544051)) = box30485_14_gram41_run0 := by decide +kernel

private theorem box30485_14_gram41_run : box30485_14_gram33_right.bind (run row30485Orientation.signs 10 0x91a4a154a2b5b7a5b26565a4a564965491544051) = box30485_14_gram41_run0 :=
  box30485_14_gram41_run0_eq

private def box30485_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram41_run0 0 0 5 6 (126067075388363) false).map Grid.toRows)
private def box30485_14_gram41_left : Option (Grid 12) := box30485_14_gram41_leftRows.map Grid.ofRows
private theorem box30485_14_gram41_left_eq : splitChild? row30485Orientation.signs box30485_14_gram41_run0 0 0 5 6 (126067075388363) false = box30485_14_gram41_left := by decide +kernel

private def box30485_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30485Orientation.signs box30485_14_gram41_run0 0 0 5 6 (126067075388363) true).map Grid.toRows)
private def box30485_14_gram41_right : Option (Grid 12) := box30485_14_gram41_rightRows.map Grid.ofRows
private theorem box30485_14_gram41_right_eq : splitChild? row30485Orientation.signs box30485_14_gram41_run0 0 0 5 6 (126067075388363) true = box30485_14_gram41_right := by decide +kernel

private def box30485_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram41_left.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054b4a24072b052b7425041b49742a6a2b44072b742b061b49742a6a2b47054b4a2b742b497a2b4b742b497b7422180a29795b692b6b865b465b26581652165b762))).map Grid.toRows)
private def box30485_14_gram42_run0 : Option (Grid 12) := box30485_14_gram42_run0Rows.map Grid.ofRows
private theorem box30485_14_gram42_run0_eq : (box30485_14_gram41_left.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054b4a24072b052b7425041b49742a6a2b44072b742b061b49742a6a2b47054b4a2b742b497a2b4b742b497b7422180a29795b692b6b865b465b26581652165b762)) = box30485_14_gram42_run0 := by decide +kernel

private def box30485_14_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram42_run0.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054))).map Grid.toRows)
private def box30485_14_gram42_run32 : Option (Grid 12) := box30485_14_gram42_run32Rows.map Grid.ofRows
private theorem box30485_14_gram42_run32_eq : (box30485_14_gram42_run0.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054)) = box30485_14_gram42_run32 := by decide +kernel

private def box30485_14_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram42_run32.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a0547054))).map Grid.toRows)
private def box30485_14_gram42_run64 : Option (Grid 12) := box30485_14_gram42_run64Rows.map Grid.ofRows
private theorem box30485_14_gram42_run64_eq : (box30485_14_gram42_run32.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a0547054)) = box30485_14_gram42_run64 := by decide +kernel

private def box30485_14_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram42_run64.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba))).map Grid.toRows)
private def box30485_14_gram42_run96 : Option (Grid 12) := box30485_14_gram42_run96Rows.map Grid.ofRows
private theorem box30485_14_gram42_run96_eq : (box30485_14_gram42_run64.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba)) = box30485_14_gram42_run96 := by decide +kernel

private def box30485_14_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram42_run96.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150))).map Grid.toRows)
private def box30485_14_gram42_run128 : Option (Grid 12) := box30485_14_gram42_run128Rows.map Grid.ofRows
private theorem box30485_14_gram42_run128_eq : (box30485_14_gram42_run96.bind (run row30485Orientation.signs 32 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150)) = box30485_14_gram42_run128 := by decide +kernel

private def box30485_14_gram42_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram42_run128.bind (run row30485Orientation.signs 1 0x21b9))).map Grid.toRows)
private def box30485_14_gram42_run160 : Option (Grid 12) := box30485_14_gram42_run160Rows.map Grid.ofRows
private theorem box30485_14_gram42_run160_eq : (box30485_14_gram42_run128.bind (run row30485Orientation.signs 1 0x21b9)) = box30485_14_gram42_run160 := by decide +kernel

private theorem box30485_14_gram42_run : box30485_14_gram41_left.bind (run row30485Orientation.signs 161 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054b4a24072b052b7425041b49742a6a2b44072b742b061b49742a6a2b47054b4a2b742b497a2b4b742b497b7422180a29795b692b6b865b465b26581652165b762) = box30485_14_gram42_run160 :=
  run_from_eq row30485Orientation.signs 32 129 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054b4a24072b052b7425041b49742a6a2b44072b742b061b49742a6a2b47054b4a2b742b497a2b4b742b497b7422180a29795b692b6b865b465b26581652165b762 box30485_14_gram42_run0_eq (run_from_eq row30485Orientation.signs 32 97 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054 box30485_14_gram42_run32_eq (run_from_eq row30485Orientation.signs 32 65 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a0547054 box30485_14_gram42_run64_eq (run_from_eq row30485Orientation.signs 32 33 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba box30485_14_gram42_run96_eq (run_from_eq row30485Orientation.signs 32 1 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150 box30485_14_gram42_run128_eq (box30485_14_gram42_run160_eq)))))

def box30485_14_gram42 : Tree 12 := .close 161 0x21b9b2a9a9b791b7219792b621b696b5b175ba749574a274927491747154b742547174517541712074ba70bab7a9ba647154b7627562b74297427451b46076502150712092ba71a995b791b7b497a29742a6b185a2b492747054a08260824072b7627562b0526052b74297425061745140515041b8a0b460765021508120712092ba71a9b497a29742a682b5a2b4927491747054a0826082a07240727562b052b74250615041b8a02180b460a1607650712092bab497a29742a682b5a2b4a054705480736082a0724072b052b742504187b0b460b85092bab497a29742a687b582b5a2b47054b4a240727562b0526052b7425041b850765092bab49742a6a2b47054b4a24072b052b7425041b49742a6a2b44072b742b061b49742a6a2b47054b4a2b742b497a2b4b742b497b7422180a29795b692b6b865b465b26581652165b762
private theorem box30485_14_gram42_checked : box30485_14_gram42.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram41_left = true :=
  Tree.checkToFrom_close_eq box30485_14_gram42_run (by decide +kernel)

private def box30485_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram41_right.bind (run row30485Orientation.signs 5 0x6521218021b6b2658165))).map Grid.toRows)
private def box30485_14_gram43_run0 : Option (Grid 12) := box30485_14_gram43_run0Rows.map Grid.ofRows
private theorem box30485_14_gram43_run0_eq : (box30485_14_gram41_right.bind (run row30485Orientation.signs 5 0x6521218021b6b2658165)) = box30485_14_gram43_run0 := by decide +kernel

private theorem box30485_14_gram43_run : box30485_14_gram41_right.bind (run row30485Orientation.signs 5 0x6521218021b6b2658165) = box30485_14_gram43_run0 :=
  box30485_14_gram43_run0_eq

def box30485_14_gram43 : Tree 12 := .close 5 0x6521218021b6b2658165
private theorem box30485_14_gram43_checked : box30485_14_gram43.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram41_right = true :=
  Tree.checkToFrom_close_eq box30485_14_gram43_run (by decide +kernel)

def box30485_14_gram41 : Tree 12 := .split 10 0x91a4a154a2b5b7a5b26565a4a564965491544051 5 6 (126067075388363) box30485_14_gram42 box30485_14_gram43
private theorem box30485_14_gram41_checked : box30485_14_gram41.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram41_run box30485_14_gram41_left_eq box30485_14_gram41_right_eq box30485_14_gram42_checked box30485_14_gram43_checked

def box30485_14_gram33 : Tree 12 := .split 1 0x5086 4 5 (55364145811542) box30485_14_gram34 box30485_14_gram41
private theorem box30485_14_gram33_checked : box30485_14_gram33.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram32_left = true :=
  Tree.checkToFrom_split_eq box30485_14_gram33_run box30485_14_gram33_left_eq box30485_14_gram33_right_eq box30485_14_gram34_checked box30485_14_gram41_checked

private def box30485_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30485_14_gram32_right.bind (run row30485Orientation.signs 5 0x70434382846570544051))).map Grid.toRows)
private def box30485_14_gram44_run0 : Option (Grid 12) := box30485_14_gram44_run0Rows.map Grid.ofRows
private theorem box30485_14_gram44_run0_eq : (box30485_14_gram32_right.bind (run row30485Orientation.signs 5 0x70434382846570544051)) = box30485_14_gram44_run0 := by decide +kernel

private theorem box30485_14_gram44_run : box30485_14_gram32_right.bind (run row30485Orientation.signs 5 0x70434382846570544051) = box30485_14_gram44_run0 :=
  box30485_14_gram44_run0_eq

def box30485_14_gram44 : Tree 12 := .close 5 0x70434382846570544051
private theorem box30485_14_gram44_checked : box30485_14_gram44.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box30485_14_gram44_run (by decide +kernel)

def box30485_14_gram32 : Tree 12 := .split 2 0x76a55061 4 5 (81949929364375) box30485_14_gram33 box30485_14_gram44
theorem box30485_14_gram32_checked : box30485_14_gram32.checkToFrom row30485Orientation.signs (fun _ => false) box30485_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30485_14_gram32_run box30485_14_gram32_left_eq box30485_14_gram32_right_eq box30485_14_gram33_checked box30485_14_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
