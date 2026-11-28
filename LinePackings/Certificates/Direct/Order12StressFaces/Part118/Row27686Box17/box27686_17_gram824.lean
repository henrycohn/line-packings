module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram823_left.bind (run row27686Orientation.signs 14 0x765363727081327080737653637287a1708132708173807387a175a1))).map Grid.toRows)
private def box27686_17_gram824_run0 : Option (Grid 12) := box27686_17_gram824_run0Rows.map Grid.ofRows
private theorem box27686_17_gram824_run0_eq : (box27686_17_gram823_left.bind (run row27686Orientation.signs 14 0x765363727081327080737653637287a1708132708173807387a175a1)) = box27686_17_gram824_run0 := by decide +kernel

private theorem box27686_17_gram824_run : box27686_17_gram823_left.bind (run row27686Orientation.signs 14 0x765363727081327080737653637287a1708132708173807387a175a1) = box27686_17_gram824_run0 :=
  box27686_17_gram824_run0_eq

private def box27686_17_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram824_run0 0 0 3 7 (99804057662636) false).map Grid.toRows)
private def box27686_17_gram824_left : Option (Grid 12) := box27686_17_gram824_leftRows.map Grid.ofRows
private theorem box27686_17_gram824_left_eq : splitChild? row27686Orientation.signs box27686_17_gram824_run0 0 0 3 7 (99804057662636) false = box27686_17_gram824_left := by decide +kernel

private def box27686_17_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram824_run0 0 0 3 7 (99804057662636) true).map Grid.toRows)
private def box27686_17_gram824_right : Option (Grid 12) := box27686_17_gram824_rightRows.map Grid.ofRows
private theorem box27686_17_gram824_right_eq : splitChild? row27686Orientation.signs box27686_17_gram824_run0 0 0 3 7 (99804057662636) true = box27686_17_gram824_right := by decide +kernel

private def box27686_17_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram824_left.bind (run row27686Orientation.signs 14 0x847363723270b7839183b083708191809830b3a881738073a3717031))).map Grid.toRows)
private def box27686_17_gram825_run0 : Option (Grid 12) := box27686_17_gram825_run0Rows.map Grid.ofRows
private theorem box27686_17_gram825_run0_eq : (box27686_17_gram824_left.bind (run row27686Orientation.signs 14 0x847363723270b7839183b083708191809830b3a881738073a3717031)) = box27686_17_gram825_run0 := by decide +kernel

private theorem box27686_17_gram825_run : box27686_17_gram824_left.bind (run row27686Orientation.signs 14 0x847363723270b7839183b083708191809830b3a881738073a3717031) = box27686_17_gram825_run0 :=
  box27686_17_gram825_run0_eq

private def box27686_17_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram825_run0 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram825_left : Option (Grid 12) := box27686_17_gram825_leftRows.map Grid.ofRows
private theorem box27686_17_gram825_left_eq : splitChild? row27686Orientation.signs box27686_17_gram825_run0 0 0 1 7 (-34295154944767) false = box27686_17_gram825_left := by decide +kernel

private def box27686_17_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram825_run0 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram825_right : Option (Grid 12) := box27686_17_gram825_rightRows.map Grid.ofRows
private theorem box27686_17_gram825_right_eq : splitChild? row27686Orientation.signs box27686_17_gram825_run0 0 0 1 7 (-34295154944767) true = box27686_17_gram825_right := by decide +kernel

private def box27686_17_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram825_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741))).map Grid.toRows)
private def box27686_17_gram826_run0 : Option (Grid 12) := box27686_17_gram826_run0Rows.map Grid.ofRows
private theorem box27686_17_gram826_run0_eq : (box27686_17_gram825_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741)) = box27686_17_gram826_run0 := by decide +kernel

private theorem box27686_17_gram826_run : box27686_17_gram825_left.bind (run row27686Orientation.signs 9 0x98719741917497839183817387a198719741) = box27686_17_gram826_run0 :=
  box27686_17_gram826_run0_eq

def box27686_17_gram826 : Tree 12 := .close 9 0x98719741917497839183817387a198719741
private theorem box27686_17_gram826_checked : box27686_17_gram826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram825_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram826_run (by decide +kernel)

private def box27686_17_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram825_right.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b1839183857382735273817361738073765387a184a14081a67154715371754163703270b3a8b193a98381737653607287a175a184a1a4715471a371537175417031))).map Grid.toRows)
private def box27686_17_gram827_run0 : Option (Grid 12) := box27686_17_gram827_run0Rows.map Grid.ofRows
private theorem box27686_17_gram827_run0_eq : (box27686_17_gram825_right.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b1839183857382735273817361738073765387a184a14081a67154715371754163703270b3a8b193a98381737653607287a175a184a1a4715471a371537175417031)) = box27686_17_gram827_run0 := by decide +kernel

private def box27686_17_gram827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram827_run0.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b183))).map Grid.toRows)
private def box27686_17_gram827_run32 : Option (Grid 12) := box27686_17_gram827_run32Rows.map Grid.ofRows
private theorem box27686_17_gram827_run32_eq : (box27686_17_gram827_run0.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b183)) = box27686_17_gram827_run32 := by decide +kernel

private def box27686_17_gram827_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram827_run32.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087))).map Grid.toRows)
private def box27686_17_gram827_run64 : Option (Grid 12) := box27686_17_gram827_run64Rows.map Grid.ofRows
private theorem box27686_17_gram827_run64_eq : (box27686_17_gram827_run32.bind (run row27686Orientation.signs 32 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087)) = box27686_17_gram827_run64 := by decide +kernel

private def box27686_17_gram827_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram827_run64.bind (run row27686Orientation.signs 23 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b48021808640))).map Grid.toRows)
private def box27686_17_gram827_run96 : Option (Grid 12) := box27686_17_gram827_run96Rows.map Grid.ofRows
private theorem box27686_17_gram827_run96_eq : (box27686_17_gram827_run64.bind (run row27686Orientation.signs 23 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b48021808640)) = box27686_17_gram827_run96 := by decide +kernel

private theorem box27686_17_gram827_run : box27686_17_gram825_right.bind (run row27686Orientation.signs 119 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b1839183857382735273817361738073765387a184a14081a67154715371754163703270b3a8b193a98381737653607287a175a184a1a4715471a371537175417031) = box27686_17_gram827_run96 :=
  run_from_eq row27686Orientation.signs 32 87 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b1839183857382735273817361738073765387a184a14081a67154715371754163703270b3a8b193a98381737653607287a175a184a1a4715471a371537175417031 box27686_17_gram827_run0_eq (run_from_eq row27686Orientation.signs 32 55 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b183 box27686_17_gram827_run32_eq (run_from_eq row27686Orientation.signs 32 23 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087 box27686_17_gram827_run64_eq (box27686_17_gram827_run96_eq)))

def box27686_17_gram827 : Tree 12 := .close 119 0x98b2983292a1a981b281a2718271923198b09280213032103287218782b6b276b194b0627632b780b480218086406387608782b6b27664a58673a653b06276326490b780637096b863876087b253b06276326370b09863876087b586528664a5a653b25376326370864063a86087b586528664a5a65376534081a6718541849063708640608764a561a561738073a653765387a184a1b7814081a671537175419831903184906370608761a5b1839183857382735273817361738073765387a184a14081a67154715371754163703270b3a8b193a98381737653607287a175a184a1a4715471a371537175417031
private theorem box27686_17_gram827_checked : box27686_17_gram827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram825_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram827_run (by decide +kernel)

def box27686_17_gram825 : Tree 12 := .split 14 0x847363723270b7839183b083708191809830b3a881738073a3717031 1 7 (-34295154944767) box27686_17_gram826 box27686_17_gram827
private theorem box27686_17_gram825_checked : box27686_17_gram825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram824_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram825_run box27686_17_gram825_left_eq box27686_17_gram825_right_eq box27686_17_gram826_checked box27686_17_gram827_checked

private def box27686_17_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram824_right.bind (run row27686Orientation.signs 32 0x765363707653b193b1832173849063703270b39876536072708140819831903184909183b0838173637287a132709830b783847381738073765391436372437170313270))).map Grid.toRows)
private def box27686_17_gram828_run0 : Option (Grid 12) := box27686_17_gram828_run0Rows.map Grid.ofRows
private theorem box27686_17_gram828_run0_eq : (box27686_17_gram824_right.bind (run row27686Orientation.signs 32 0x765363707653b193b1832173849063703270b39876536072708140819831903184909183b0838173637287a132709830b783847381738073765391436372437170313270)) = box27686_17_gram828_run0 := by decide +kernel

private def box27686_17_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram828_run0.bind (run row27686Orientation.signs 2 0x76536370))).map Grid.toRows)
private def box27686_17_gram828_run32 : Option (Grid 12) := box27686_17_gram828_run32Rows.map Grid.ofRows
private theorem box27686_17_gram828_run32_eq : (box27686_17_gram828_run0.bind (run row27686Orientation.signs 2 0x76536370)) = box27686_17_gram828_run32 := by decide +kernel

private theorem box27686_17_gram828_run : box27686_17_gram824_right.bind (run row27686Orientation.signs 34 0x765363707653b193b1832173849063703270b39876536072708140819831903184909183b0838173637287a132709830b783847381738073765391436372437170313270) = box27686_17_gram828_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x765363707653b193b1832173849063703270b39876536072708140819831903184909183b0838173637287a132709830b783847381738073765391436372437170313270 box27686_17_gram828_run0_eq (box27686_17_gram828_run32_eq)

private def box27686_17_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram828_run32 0 0 1 7 (-34295154944767) false).map Grid.toRows)
private def box27686_17_gram828_left : Option (Grid 12) := box27686_17_gram828_leftRows.map Grid.ofRows
private theorem box27686_17_gram828_left_eq : splitChild? row27686Orientation.signs box27686_17_gram828_run32 0 0 1 7 (-34295154944767) false = box27686_17_gram828_left := by decide +kernel

private def box27686_17_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram828_run32 0 0 1 7 (-34295154944767) true).map Grid.toRows)
private def box27686_17_gram828_right : Option (Grid 12) := box27686_17_gram828_rightRows.map Grid.ofRows
private theorem box27686_17_gram828_right_eq : splitChild? row27686Orientation.signs box27686_17_gram828_run32 0 0 1 7 (-34295154944767) true = box27686_17_gram828_right := by decide +kernel

private def box27686_17_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram828_left.bind (run row27686Orientation.signs 3 0x817484a1a471))).map Grid.toRows)
private def box27686_17_gram829_run0 : Option (Grid 12) := box27686_17_gram829_run0Rows.map Grid.ofRows
private theorem box27686_17_gram829_run0_eq : (box27686_17_gram828_left.bind (run row27686Orientation.signs 3 0x817484a1a471)) = box27686_17_gram829_run0 := by decide +kernel

private theorem box27686_17_gram829_run : box27686_17_gram828_left.bind (run row27686Orientation.signs 3 0x817484a1a471) = box27686_17_gram829_run0 :=
  box27686_17_gram829_run0_eq

def box27686_17_gram829 : Tree 12 := .close 3 0x817484a1a471
private theorem box27686_17_gram829_checked : box27686_17_gram829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram828_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram829_run (by decide +kernel)

private def box27686_17_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram828_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b098b062b2a1ba81ba718640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370))).map Grid.toRows)
private def box27686_17_gram830_run0 : Option (Grid 12) := box27686_17_gram830_run0Rows.map Grid.ofRows
private theorem box27686_17_gram830_run0_eq : (box27686_17_gram828_right.bind (run row27686Orientation.signs 32 0x90b8b062b2a1b1a960b8b098b062b2a1ba81ba718640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370)) = box27686_17_gram830_run0 := by decide +kernel

private def box27686_17_gram830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram830_run0.bind (run row27686Orientation.signs 4 0x90b8b062b2a1b1a9))).map Grid.toRows)
private def box27686_17_gram830_run32 : Option (Grid 12) := box27686_17_gram830_run32Rows.map Grid.ofRows
private theorem box27686_17_gram830_run32_eq : (box27686_17_gram830_run0.bind (run row27686Orientation.signs 4 0x90b8b062b2a1b1a9)) = box27686_17_gram830_run32 := by decide +kernel

private theorem box27686_17_gram830_run : box27686_17_gram828_right.bind (run row27686Orientation.signs 36 0x90b8b062b2a1b1a960b8b098b062b2a1ba81ba718640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370) = box27686_17_gram830_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x90b8b062b2a1b1a960b8b098b062b2a1ba81ba718640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370 box27686_17_gram830_run0_eq (box27686_17_gram830_run32_eq)

def box27686_17_gram830 : Tree 12 := .close 36 0x90b8b062b2a1b1a960b8b098b062b2a1ba81ba718640b197608764a5a9839783918381738073a6537653607287a175a184a1b7817081a4715471a3715371a2717541973170316370
private theorem box27686_17_gram830_checked : box27686_17_gram830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram828_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram830_run (by decide +kernel)

def box27686_17_gram828 : Tree 12 := .split 34 0x765363707653b193b1832173849063703270b39876536072708140819831903184909183b0838173637287a132709830b783847381738073765391436372437170313270 1 7 (-34295154944767) box27686_17_gram829 box27686_17_gram830
private theorem box27686_17_gram828_checked : box27686_17_gram828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram824_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram828_run box27686_17_gram828_left_eq box27686_17_gram828_right_eq box27686_17_gram829_checked box27686_17_gram830_checked

def box27686_17_gram824 : Tree 12 := .split 14 0x765363727081327080737653637287a1708132708173807387a175a1 3 7 (99804057662636) box27686_17_gram825 box27686_17_gram828
theorem box27686_17_gram824_checked : box27686_17_gram824.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram823_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram824_run box27686_17_gram824_left_eq box27686_17_gram824_right_eq box27686_17_gram825_checked box27686_17_gram828_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
