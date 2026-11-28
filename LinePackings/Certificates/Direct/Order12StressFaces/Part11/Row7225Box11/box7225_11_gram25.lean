module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Box11.Bounds

/-! # Gram checks for row 7225 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box7225_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram24_left.bind (run row7225Orientation.signs 3 0x405175835163))).map Grid.toRows)
private def box7225_11_gram25_run0 : Option (Grid 12) := box7225_11_gram25_run0Rows.map Grid.ofRows
private theorem box7225_11_gram25_run0_eq : (box7225_11_gram24_left.bind (run row7225Orientation.signs 3 0x405175835163)) = box7225_11_gram25_run0 := by decide +kernel

private theorem box7225_11_gram25_run : box7225_11_gram24_left.bind (run row7225Orientation.signs 3 0x405175835163) = box7225_11_gram25_run0 :=
  box7225_11_gram25_run0_eq

private def box7225_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram25_run0 0 0 3 10 (-67838761100689) false).map Grid.toRows)
private def box7225_11_gram25_left : Option (Grid 12) := box7225_11_gram25_leftRows.map Grid.ofRows
private theorem box7225_11_gram25_left_eq : splitChild? row7225Orientation.signs box7225_11_gram25_run0 0 0 3 10 (-67838761100689) false = box7225_11_gram25_left := by decide +kernel

private def box7225_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram25_run0 0 0 3 10 (-67838761100689) true).map Grid.toRows)
private def box7225_11_gram25_right : Option (Grid 12) := box7225_11_gram25_rightRows.map Grid.ofRows
private theorem box7225_11_gram25_right_eq : splitChild? row7225Orientation.signs box7225_11_gram25_run0 0 0 3 10 (-67838761100689) true = box7225_11_gram25_right := by decide +kernel

private def box7225_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram25_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873))).map Grid.toRows)
private def box7225_11_gram26_run0 : Option (Grid 12) := box7225_11_gram26_run0Rows.map Grid.ofRows
private theorem box7225_11_gram26_run0_eq : (box7225_11_gram25_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873)) = box7225_11_gram26_run0 := by decide +kernel

private theorem box7225_11_gram26_run : box7225_11_gram25_left.bind (run row7225Orientation.signs 5 0x513053a7a38575a3a873) = box7225_11_gram26_run0 :=
  box7225_11_gram26_run0_eq

def box7225_11_gram26 : Tree 12 := .close 5 0x513053a7a38575a3a873
private theorem box7225_11_gram26_checked : box7225_11_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram26_run (by decide +kernel)

private def box7225_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram25_right.bind (run row7225Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box7225_11_gram27_run0 : Option (Grid 12) := box7225_11_gram27_run0Rows.map Grid.ofRows
private theorem box7225_11_gram27_run0_eq : (box7225_11_gram25_right.bind (run row7225Orientation.signs 2 0x40314310)) = box7225_11_gram27_run0 := by decide +kernel

private theorem box7225_11_gram27_run : box7225_11_gram25_right.bind (run row7225Orientation.signs 2 0x40314310) = box7225_11_gram27_run0 :=
  box7225_11_gram27_run0_eq

private def box7225_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram27_run0 0 0 0 5 (137890593688043) false).map Grid.toRows)
private def box7225_11_gram27_left : Option (Grid 12) := box7225_11_gram27_leftRows.map Grid.ofRows
private theorem box7225_11_gram27_left_eq : splitChild? row7225Orientation.signs box7225_11_gram27_run0 0 0 0 5 (137890593688043) false = box7225_11_gram27_left := by decide +kernel

private def box7225_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram27_run0 0 0 0 5 (137890593688043) true).map Grid.toRows)
private def box7225_11_gram27_right : Option (Grid 12) := box7225_11_gram27_rightRows.map Grid.ofRows
private theorem box7225_11_gram27_right_eq : splitChild? row7225Orientation.signs box7225_11_gram27_run0 0 0 0 5 (137890593688043) true = box7225_11_gram27_right := by decide +kernel

private theorem box7225_11_gram28_run : box7225_11_gram27_left.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram27_left :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram27_left

private def box7225_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram27_left 0 0 3 5 (-94017899261327) false).map Grid.toRows)
private def box7225_11_gram28_left : Option (Grid 12) := box7225_11_gram28_leftRows.map Grid.ofRows
private theorem box7225_11_gram28_left_eq : splitChild? row7225Orientation.signs box7225_11_gram27_left 0 0 3 5 (-94017899261327) false = box7225_11_gram28_left := by decide +kernel

private def box7225_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram27_left 0 0 3 5 (-94017899261327) true).map Grid.toRows)
private def box7225_11_gram28_right : Option (Grid 12) := box7225_11_gram28_rightRows.map Grid.ofRows
private theorem box7225_11_gram28_right_eq : splitChild? row7225Orientation.signs box7225_11_gram27_left 0 0 3 5 (-94017899261327) true = box7225_11_gram28_right := by decide +kernel

private def box7225_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram28_left.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481b571b07132618431643180314031b870325065204310b086b1658153b062b571405165315031b8706130b187b586b286b0867583718351838673516387536053))).map Grid.toRows)
private def box7225_11_gram29_run0 : Option (Grid 12) := box7225_11_gram29_run0Rows.map Grid.ofRows
private theorem box7225_11_gram29_run0_eq : (box7225_11_gram28_left.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481b571b07132618431643180314031b870325065204310b086b1658153b062b571405165315031b8706130b187b586b286b0867583718351838673516387536053)) = box7225_11_gram29_run0 := by decide +kernel

private def box7225_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram29_run0.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481))).map Grid.toRows)
private def box7225_11_gram29_run32 : Option (Grid 12) := box7225_11_gram29_run32Rows.map Grid.ofRows
private theorem box7225_11_gram29_run32_eq : (box7225_11_gram29_run0.bind (run row7225Orientation.signs 32 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481)) = box7225_11_gram29_run32 := by decide +kernel

private def box7225_11_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram29_run32.bind (run row7225Orientation.signs 4 0xb561b541b165b194))).map Grid.toRows)
private def box7225_11_gram29_run64 : Option (Grid 12) := box7225_11_gram29_run64Rows.map Grid.ofRows
private theorem box7225_11_gram29_run64_eq : (box7225_11_gram29_run32.bind (run row7225Orientation.signs 4 0xb561b541b165b194)) = box7225_11_gram29_run64 := by decide +kernel

private theorem box7225_11_gram29_run : box7225_11_gram28_left.bind (run row7225Orientation.signs 68 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481b571b07132618431643180314031b870325065204310b086b1658153b062b571405165315031b8706130b187b586b286b0867583718351838673516387536053) = box7225_11_gram29_run64 :=
  run_from_eq row7225Orientation.signs 32 36 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481b571b07132618431643180314031b870325065204310b086b1658153b062b571405165315031b8706130b187b586b286b0867583718351838673516387536053 box7225_11_gram29_run0_eq (run_from_eq row7225Orientation.signs 32 4 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481 box7225_11_gram29_run32_eq (box7225_11_gram29_run64_eq))

def box7225_11_gram29 : Tree 12 := .close 68 0xb561b541b165b19454a3b4514351b541b1659165b19454a3b571b45143516521213096b895b8b165916554a3b57132616521b480b87021305410431096b895b8b0868465b1656481b571b07132618431643180314031b870325065204310b086b1658153b062b571405165315031b8706130b187b586b286b0867583718351838673516387536053
private theorem box7225_11_gram29_checked : box7225_11_gram29.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram29_run (by decide +kernel)

private def box7225_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram28_right.bind (run row7225Orientation.signs 12 0x4031213043103261615342514051a1835183a85364538153))).map Grid.toRows)
private def box7225_11_gram30_run0 : Option (Grid 12) := box7225_11_gram30_run0Rows.map Grid.ofRows
private theorem box7225_11_gram30_run0_eq : (box7225_11_gram28_right.bind (run row7225Orientation.signs 12 0x4031213043103261615342514051a1835183a85364538153)) = box7225_11_gram30_run0 := by decide +kernel

private theorem box7225_11_gram30_run : box7225_11_gram28_right.bind (run row7225Orientation.signs 12 0x4031213043103261615342514051a1835183a85364538153) = box7225_11_gram30_run0 :=
  box7225_11_gram30_run0_eq

private def box7225_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram30_run0 0 0 3 10 (-46667365752894) false).map Grid.toRows)
private def box7225_11_gram30_left : Option (Grid 12) := box7225_11_gram30_leftRows.map Grid.ofRows
private theorem box7225_11_gram30_left_eq : splitChild? row7225Orientation.signs box7225_11_gram30_run0 0 0 3 10 (-46667365752894) false = box7225_11_gram30_left := by decide +kernel

private def box7225_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram30_run0 0 0 3 10 (-46667365752894) true).map Grid.toRows)
private def box7225_11_gram30_right : Option (Grid 12) := box7225_11_gram30_rightRows.map Grid.ofRows
private theorem box7225_11_gram30_right_eq : splitChild? row7225Orientation.signs box7225_11_gram30_run0 0 0 3 10 (-46667365752894) true = box7225_11_gram30_right := by decide +kernel

private def box7225_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram30_left.bind (run row7225Orientation.signs 32 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a08370836083a87386738073a163b0627251403121304310321096b8b8a793a6b286928687a386a375a364a3a183a873a673a853a6533261a63140316521213043103210))).map Grid.toRows)
private def box7225_11_gram31_run0 : Option (Grid 12) := box7225_11_gram31_run0Rows.map Grid.ofRows
private theorem box7225_11_gram31_run0_eq : (box7225_11_gram30_left.bind (run row7225Orientation.signs 32 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a08370836083a87386738073a163b0627251403121304310321096b8b8a793a6b286928687a386a375a364a3a183a873a673a853a6533261a63140316521213043103210)) = box7225_11_gram31_run0 := by decide +kernel

private def box7225_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram31_run0.bind (run row7225Orientation.signs 32 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a0837083))).map Grid.toRows)
private def box7225_11_gram31_run32 : Option (Grid 12) := box7225_11_gram31_run32Rows.map Grid.ofRows
private theorem box7225_11_gram31_run32_eq : (box7225_11_gram31_run0.bind (run row7225Orientation.signs 32 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a0837083)) = box7225_11_gram31_run32 := by decide +kernel

private def box7225_11_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram31_run32.bind (run row7225Orientation.signs 30 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210))).map Grid.toRows)
private def box7225_11_gram31_run64 : Option (Grid 12) := box7225_11_gram31_run64Rows.map Grid.ofRows
private theorem box7225_11_gram31_run64_eq : (box7225_11_gram31_run32.bind (run row7225Orientation.signs 30 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210)) = box7225_11_gram31_run64 := by decide +kernel

private theorem box7225_11_gram31_run : box7225_11_gram30_left.bind (run row7225Orientation.signs 94 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a08370836083a87386738073a163b0627251403121304310321096b8b8a793a6b286928687a386a375a364a3a183a873a673a853a6533261a63140316521213043103210) = box7225_11_gram31_run64 :=
  run_from_eq row7225Orientation.signs 32 62 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a08370836083a87386738073a163b0627251403121304310321096b8b8a793a6b286928687a386a375a364a3a183a873a673a853a6533261a63140316521213043103210 box7225_11_gram31_run0_eq (run_from_eq row7225Orientation.signs 32 30 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a0837083 box7225_11_gram31_run32_eq (box7225_11_gram31_run64_eq))

def box7225_11_gram31 : Tree 12 := .close 94 0x71b661b5b15454a37183b571b561435176216521217051a6b586b165b19487a354a3917292717261725176216521432154a042a09780b48021703210b5a784a651a6ba86b08642a5a285a86540a370838073a063a653a261826172617251904164314031652143218170217042103210b8a791a6a9837183a08370836083a87386738073a163b0627251403121304310321096b8b8a793a6b286928687a386a375a364a3a183a873a673a853a6533261a63140316521213043103210
private theorem box7225_11_gram31_checked : box7225_11_gram31.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram30_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram31_run (by decide +kernel)

private def box7225_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram30_right.bind (run row7225Orientation.signs 1 0xa631))).map Grid.toRows)
private def box7225_11_gram32_run0 : Option (Grid 12) := box7225_11_gram32_run0Rows.map Grid.ofRows
private theorem box7225_11_gram32_run0_eq : (box7225_11_gram30_right.bind (run row7225Orientation.signs 1 0xa631)) = box7225_11_gram32_run0 := by decide +kernel

private theorem box7225_11_gram32_run : box7225_11_gram30_right.bind (run row7225Orientation.signs 1 0xa631) = box7225_11_gram32_run0 :=
  box7225_11_gram32_run0_eq

private def box7225_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram32_run0 0 0 0 5 (119870620504698) false).map Grid.toRows)
private def box7225_11_gram32_left : Option (Grid 12) := box7225_11_gram32_leftRows.map Grid.ofRows
private theorem box7225_11_gram32_left_eq : splitChild? row7225Orientation.signs box7225_11_gram32_run0 0 0 0 5 (119870620504698) false = box7225_11_gram32_left := by decide +kernel

private def box7225_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram32_run0 0 0 0 5 (119870620504698) true).map Grid.toRows)
private def box7225_11_gram32_right : Option (Grid 12) := box7225_11_gram32_rightRows.map Grid.ofRows
private theorem box7225_11_gram32_right_eq : splitChild? row7225Orientation.signs box7225_11_gram32_run0 0 0 0 5 (119870620504698) true = box7225_11_gram32_right := by decide +kernel

private theorem box7225_11_gram33_run : box7225_11_gram32_left.bind (run row7225Orientation.signs 0 0x0) = box7225_11_gram32_left :=
  run_from_zero row7225Orientation.signs 0 box7225_11_gram32_left

private def box7225_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram32_left 0 0 3 5 (-82597577785289) false).map Grid.toRows)
private def box7225_11_gram33_left : Option (Grid 12) := box7225_11_gram33_leftRows.map Grid.ofRows
private theorem box7225_11_gram33_left_eq : splitChild? row7225Orientation.signs box7225_11_gram32_left 0 0 3 5 (-82597577785289) false = box7225_11_gram33_left := by decide +kernel

private def box7225_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram32_left 0 0 3 5 (-82597577785289) true).map Grid.toRows)
private def box7225_11_gram33_right : Option (Grid 12) := box7225_11_gram33_rightRows.map Grid.ofRows
private theorem box7225_11_gram33_right_eq : splitChild? row7225Orientation.signs box7225_11_gram32_left 0 0 3 5 (-82597577785289) true = box7225_11_gram33_right := by decide +kernel

private def box7225_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram33_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b1a454a3ba71b4514351b450b086b16554a3b571b071435164316031403165214310b165615354a1b571405165212150b187b586a1547583a1837183518386735163a8538753))).map Grid.toRows)
private def box7225_11_gram34_run0 : Option (Grid 12) := box7225_11_gram34_run0Rows.map Grid.ofRows
private theorem box7225_11_gram34_run0_eq : (box7225_11_gram33_left.bind (run row7225Orientation.signs 32 0x65b4b56454a3b571b45164514351b541b1a454a3ba71b4514351b450b086b16554a3b571b071435164316031403165214310b165615354a1b571405165212150b187b586a1547583a1837183518386735163a8538753)) = box7225_11_gram34_run0 := by decide +kernel

private def box7225_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram34_run0.bind (run row7225Orientation.signs 11 0x65b4b56454a3b571b45164514351b541b1a454a3ba71))).map Grid.toRows)
private def box7225_11_gram34_run32 : Option (Grid 12) := box7225_11_gram34_run32Rows.map Grid.ofRows
private theorem box7225_11_gram34_run32_eq : (box7225_11_gram34_run0.bind (run row7225Orientation.signs 11 0x65b4b56454a3b571b45164514351b541b1a454a3ba71)) = box7225_11_gram34_run32 := by decide +kernel

private theorem box7225_11_gram34_run : box7225_11_gram33_left.bind (run row7225Orientation.signs 43 0x65b4b56454a3b571b45164514351b541b1a454a3ba71b4514351b450b086b16554a3b571b071435164316031403165214310b165615354a1b571405165212150b187b586a1547583a1837183518386735163a8538753) = box7225_11_gram34_run32 :=
  run_from_eq row7225Orientation.signs 32 11 0x65b4b56454a3b571b45164514351b541b1a454a3ba71b4514351b450b086b16554a3b571b071435164316031403165214310b165615354a1b571405165212150b187b586a1547583a1837183518386735163a8538753 box7225_11_gram34_run0_eq (box7225_11_gram34_run32_eq)

def box7225_11_gram34 : Tree 12 := .close 43 0x65b4b56454a3b571b45164514351b541b1a454a3ba71b4514351b450b086b16554a3b571b071435164316031403165214310b165615354a1b571405165212150b187b586a1547583a1837183518386735163a8538753
private theorem box7225_11_gram34_checked : box7225_11_gram34.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram34_run (by decide +kernel)

private def box7225_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram33_right.bind (run row7225Orientation.signs 3 0x518364538153))).map Grid.toRows)
private def box7225_11_gram35_run0 : Option (Grid 12) := box7225_11_gram35_run0Rows.map Grid.ofRows
private theorem box7225_11_gram35_run0_eq : (box7225_11_gram33_right.bind (run row7225Orientation.signs 3 0x518364538153)) = box7225_11_gram35_run0 := by decide +kernel

private theorem box7225_11_gram35_run : box7225_11_gram33_right.bind (run row7225Orientation.signs 3 0x518364538153) = box7225_11_gram35_run0 :=
  box7225_11_gram35_run0_eq

private def box7225_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram35_run0 0 0 3 10 (-36081668078996) false).map Grid.toRows)
private def box7225_11_gram35_left : Option (Grid 12) := box7225_11_gram35_leftRows.map Grid.ofRows
private theorem box7225_11_gram35_left_eq : splitChild? row7225Orientation.signs box7225_11_gram35_run0 0 0 3 10 (-36081668078996) false = box7225_11_gram35_left := by decide +kernel

private def box7225_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram35_run0 0 0 3 10 (-36081668078996) true).map Grid.toRows)
private def box7225_11_gram35_right : Option (Grid 12) := box7225_11_gram35_rightRows.map Grid.ofRows
private theorem box7225_11_gram35_right_eq : splitChild? row7225Orientation.signs box7225_11_gram35_run0 0 0 3 10 (-36081668078996) true = box7225_11_gram35_right := by decide +kernel

private def box7225_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram35_left.bind (run row7225Orientation.signs 32 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a6537653615372514051643140316521432142a051702170a2507250321096b8b8a7b3a7b38690a487a386a375a365a364a3a983a673a063a853a653a05372516521))).map Grid.toRows)
private def box7225_11_gram36_run0 : Option (Grid 12) := box7225_11_gram36_run0Rows.map Grid.ofRows
private theorem box7225_11_gram36_run0_eq : (box7225_11_gram35_left.bind (run row7225Orientation.signs 32 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a6537653615372514051643140316521432142a051702170a2507250321096b8b8a7b3a7b38690a487a386a375a365a364a3a983a673a063a853a653a05372516521)) = box7225_11_gram36_run0 := by decide +kernel

private def box7225_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram36_run0.bind (run row7225Orientation.signs 32 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a653))).map Grid.toRows)
private def box7225_11_gram36_run32 : Option (Grid 12) := box7225_11_gram36_run32Rows.map Grid.ofRows
private theorem box7225_11_gram36_run32_eq : (box7225_11_gram36_run0.bind (run row7225Orientation.signs 32 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a653)) = box7225_11_gram36_run32 := by decide +kernel

private def box7225_11_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram36_run32.bind (run row7225Orientation.signs 7 0xb15454a3b1624351b251b5412170))).map Grid.toRows)
private def box7225_11_gram36_run64 : Option (Grid 12) := box7225_11_gram36_run64Rows.map Grid.ofRows
private theorem box7225_11_gram36_run64_eq : (box7225_11_gram36_run32.bind (run row7225Orientation.signs 7 0xb15454a3b1624351b251b5412170)) = box7225_11_gram36_run64 := by decide +kernel

private theorem box7225_11_gram36_run : box7225_11_gram35_left.bind (run row7225Orientation.signs 71 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a6537653615372514051643140316521432142a051702170a2507250321096b8b8a7b3a7b38690a487a386a375a365a364a3a983a673a063a853a653a05372516521) = box7225_11_gram36_run64 :=
  run_from_eq row7225Orientation.signs 32 39 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a6537653615372514051643140316521432142a051702170a2507250321096b8b8a7b3a7b38690a487a386a375a365a364a3a983a673a063a853a653a05372516521 box7225_11_gram36_run0_eq (run_from_eq row7225Orientation.signs 32 7 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a653 box7225_11_gram36_run32_eq (box7225_11_gram36_run64_eq))

def box7225_11_gram36 : Tree 12 := .close 71 0xb15454a3b1624351b251b5412170b450b586b2868265b165b19454a391729271726143517251652154a09780b48051702170b5a784a691a6ba869286b08671837083608386738073b063a063a6537653615372514051643140316521432142a051702170a2507250321096b8b8a7b3a7b38690a487a386a375a365a364a3a983a673a063a853a653a05372516521
private theorem box7225_11_gram36_checked : box7225_11_gram36.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram36_run (by decide +kernel)

private def box7225_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram35_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a8b3a7b187b58687a386a375a3a183a853a6536521))).map Grid.toRows)
private def box7225_11_gram37_run0 : Option (Grid 12) := box7225_11_gram37_run0Rows.map Grid.ofRows
private theorem box7225_11_gram37_run0_eq : (box7225_11_gram35_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a8b3a7b187b58687a386a375a3a183a853a6536521)) = box7225_11_gram37_run0 := by decide +kernel

private theorem box7225_11_gram37_run : box7225_11_gram35_right.bind (run row7225Orientation.signs 14 0x7183b573b063b3a8b3a7b187b58687a386a375a3a183a853a6536521) = box7225_11_gram37_run0 :=
  box7225_11_gram37_run0_eq

private def box7225_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram37_run0 0 0 0 5 (110860633913025) false).map Grid.toRows)
private def box7225_11_gram37_left : Option (Grid 12) := box7225_11_gram37_leftRows.map Grid.ofRows
private theorem box7225_11_gram37_left_eq : splitChild? row7225Orientation.signs box7225_11_gram37_run0 0 0 0 5 (110860633913025) false = box7225_11_gram37_left := by decide +kernel

private def box7225_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_11_gram37_run0 0 0 0 5 (110860633913025) true).map Grid.toRows)
private def box7225_11_gram37_right : Option (Grid 12) := box7225_11_gram37_rightRows.map Grid.ofRows
private theorem box7225_11_gram37_right_eq : splitChild? row7225Orientation.signs box7225_11_gram37_run0 0 0 0 5 (110860633913025) true = box7225_11_gram37_right := by decide +kernel

private def box7225_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram37_left.bind (run row7225Orientation.signs 18 0x805282518231825032508230513053103210806581536053325160515031652121505130))).map Grid.toRows)
private def box7225_11_gram38_run0 : Option (Grid 12) := box7225_11_gram38_run0Rows.map Grid.ofRows
private theorem box7225_11_gram38_run0_eq : (box7225_11_gram37_left.bind (run row7225Orientation.signs 18 0x805282518231825032508230513053103210806581536053325160515031652121505130)) = box7225_11_gram38_run0 := by decide +kernel

private theorem box7225_11_gram38_run : box7225_11_gram37_left.bind (run row7225Orientation.signs 18 0x805282518231825032508230513053103210806581536053325160515031652121505130) = box7225_11_gram38_run0 :=
  box7225_11_gram38_run0_eq

def box7225_11_gram38 : Tree 12 := .close 18 0x805282518231825032508230513053103210806581536053325160515031652121505130
private theorem box7225_11_gram38_checked : box7225_11_gram38.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box7225_11_gram38_run (by decide +kernel)

private def box7225_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram37_right.bind (run row7225Orientation.signs 32 0xb56454a364514351b54164b5b46554a364514351b450b5a7b16554a3ba7164316521432154a042a02170a25072503210b165a0637063a653a0536053605272514251405165212150))).map Grid.toRows)
private def box7225_11_gram39_run0 : Option (Grid 12) := box7225_11_gram39_run0Rows.map Grid.ofRows
private theorem box7225_11_gram39_run0_eq : (box7225_11_gram37_right.bind (run row7225Orientation.signs 32 0xb56454a364514351b54164b5b46554a364514351b450b5a7b16554a3ba7164316521432154a042a02170a25072503210b165a0637063a653a0536053605272514251405165212150)) = box7225_11_gram39_run0 := by decide +kernel

private def box7225_11_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram39_run0.bind (run row7225Orientation.signs 4 0xb56454a364514351))).map Grid.toRows)
private def box7225_11_gram39_run32 : Option (Grid 12) := box7225_11_gram39_run32Rows.map Grid.ofRows
private theorem box7225_11_gram39_run32_eq : (box7225_11_gram39_run0.bind (run row7225Orientation.signs 4 0xb56454a364514351)) = box7225_11_gram39_run32 := by decide +kernel

private theorem box7225_11_gram39_run : box7225_11_gram37_right.bind (run row7225Orientation.signs 36 0xb56454a364514351b54164b5b46554a364514351b450b5a7b16554a3ba7164316521432154a042a02170a25072503210b165a0637063a653a0536053605272514251405165212150) = box7225_11_gram39_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0xb56454a364514351b54164b5b46554a364514351b450b5a7b16554a3ba7164316521432154a042a02170a25072503210b165a0637063a653a0536053605272514251405165212150 box7225_11_gram39_run0_eq (box7225_11_gram39_run32_eq)

def box7225_11_gram39 : Tree 12 := .close 36 0xb56454a364514351b54164b5b46554a364514351b450b5a7b16554a3ba7164316521432154a042a02170a25072503210b165a0637063a653a0536053605272514251405165212150
private theorem box7225_11_gram39_checked : box7225_11_gram39.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram39_run (by decide +kernel)

def box7225_11_gram37 : Tree 12 := .split 14 0x7183b573b063b3a8b3a7b187b58687a386a375a3a183a853a6536521 0 5 (110860633913025) box7225_11_gram38 box7225_11_gram39
private theorem box7225_11_gram37_checked : box7225_11_gram37.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram37_run box7225_11_gram37_left_eq box7225_11_gram37_right_eq box7225_11_gram38_checked box7225_11_gram39_checked

def box7225_11_gram35 : Tree 12 := .split 3 0x518364538153 3 10 (-36081668078996) box7225_11_gram36 box7225_11_gram37
private theorem box7225_11_gram35_checked : box7225_11_gram35.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram33_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram35_run box7225_11_gram35_left_eq box7225_11_gram35_right_eq box7225_11_gram36_checked box7225_11_gram37_checked

def box7225_11_gram33 : Tree 12 := .split 0 0x0 3 5 (-82597577785289) box7225_11_gram34 box7225_11_gram35
private theorem box7225_11_gram33_checked : box7225_11_gram33.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram33_run box7225_11_gram33_left_eq box7225_11_gram33_right_eq box7225_11_gram34_checked box7225_11_gram35_checked

private def box7225_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram32_right.bind (run row7225Orientation.signs 32 0x5042426164514251403164b5b46554a3b453b5716451b3514351652121303210b16554a3b5713261643154a021304310b1875163a063a653403132608730753061306520431070636153a0536053605240515120))).map Grid.toRows)
private def box7225_11_gram40_run0 : Option (Grid 12) := box7225_11_gram40_run0Rows.map Grid.ofRows
private theorem box7225_11_gram40_run0_eq : (box7225_11_gram32_right.bind (run row7225Orientation.signs 32 0x5042426164514251403164b5b46554a3b453b5716451b3514351652121303210b16554a3b5713261643154a021304310b1875163a063a653403132608730753061306520431070636153a0536053605240515120)) = box7225_11_gram40_run0 := by decide +kernel

private def box7225_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram40_run0.bind (run row7225Orientation.signs 10 0x5042426164514251403164b5b46554a3b453b571))).map Grid.toRows)
private def box7225_11_gram40_run32 : Option (Grid 12) := box7225_11_gram40_run32Rows.map Grid.ofRows
private theorem box7225_11_gram40_run32_eq : (box7225_11_gram40_run0.bind (run row7225Orientation.signs 10 0x5042426164514251403164b5b46554a3b453b571)) = box7225_11_gram40_run32 := by decide +kernel

private theorem box7225_11_gram40_run : box7225_11_gram32_right.bind (run row7225Orientation.signs 42 0x5042426164514251403164b5b46554a3b453b5716451b3514351652121303210b16554a3b5713261643154a021304310b1875163a063a653403132608730753061306520431070636153a0536053605240515120) = box7225_11_gram40_run32 :=
  run_from_eq row7225Orientation.signs 32 10 0x5042426164514251403164b5b46554a3b453b5716451b3514351652121303210b16554a3b5713261643154a021304310b1875163a063a653403132608730753061306520431070636153a0536053605240515120 box7225_11_gram40_run0_eq (box7225_11_gram40_run32_eq)

def box7225_11_gram40 : Tree 12 := .close 42 0x5042426164514251403164b5b46554a3b453b5716451b3514351652121303210b16554a3b5713261643154a021304310b1875163a063a653403132608730753061306520431070636153a0536053605240515120
private theorem box7225_11_gram40_checked : box7225_11_gram40.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram32_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram40_run (by decide +kernel)

def box7225_11_gram32 : Tree 12 := .split 1 0xa631 0 5 (119870620504698) box7225_11_gram33 box7225_11_gram40
private theorem box7225_11_gram32_checked : box7225_11_gram32.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram32_run box7225_11_gram32_left_eq box7225_11_gram32_right_eq box7225_11_gram33_checked box7225_11_gram40_checked

def box7225_11_gram30 : Tree 12 := .split 12 0x4031213043103261615342514051a1835183a85364538153 3 10 (-46667365752894) box7225_11_gram31 box7225_11_gram32
private theorem box7225_11_gram30_checked : box7225_11_gram30.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram28_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram30_run box7225_11_gram30_left_eq box7225_11_gram30_right_eq box7225_11_gram31_checked box7225_11_gram32_checked

def box7225_11_gram28 : Tree 12 := .split 0 0x0 3 5 (-94017899261327) box7225_11_gram29 box7225_11_gram30
private theorem box7225_11_gram28_checked : box7225_11_gram28.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram28_run box7225_11_gram28_left_eq box7225_11_gram28_right_eq box7225_11_gram29_checked box7225_11_gram30_checked

private def box7225_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_11_gram27_right.bind (run row7225Orientation.signs 1 0x5130))).map Grid.toRows)
private def box7225_11_gram41_run0 : Option (Grid 12) := box7225_11_gram41_run0Rows.map Grid.ofRows
private theorem box7225_11_gram41_run0_eq : (box7225_11_gram27_right.bind (run row7225Orientation.signs 1 0x5130)) = box7225_11_gram41_run0 := by decide +kernel

private theorem box7225_11_gram41_run : box7225_11_gram27_right.bind (run row7225Orientation.signs 1 0x5130) = box7225_11_gram41_run0 :=
  box7225_11_gram41_run0_eq

def box7225_11_gram41 : Tree 12 := .close 1 0x5130
private theorem box7225_11_gram41_checked : box7225_11_gram41.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box7225_11_gram41_run (by decide +kernel)

def box7225_11_gram27 : Tree 12 := .split 2 0x40314310 0 5 (137890593688043) box7225_11_gram28 box7225_11_gram41
private theorem box7225_11_gram27_checked : box7225_11_gram27.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box7225_11_gram27_run box7225_11_gram27_left_eq box7225_11_gram27_right_eq box7225_11_gram28_checked box7225_11_gram41_checked

def box7225_11_gram25 : Tree 12 := .split 3 0x405175835163 3 10 (-67838761100689) box7225_11_gram26 box7225_11_gram27
theorem box7225_11_gram25_checked : box7225_11_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box7225_11_gram25_run box7225_11_gram25_left_eq box7225_11_gram25_right_eq box7225_11_gram26_checked box7225_11_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
