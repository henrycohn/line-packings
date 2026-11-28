module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram887_run : box27686_4_gram871_right.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram871_right :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram871_right

private def box27686_4_gram887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram871_right 0 0 1 7 (-34236928158324) false).map Grid.toRows)
private def box27686_4_gram887_left : Option (Grid 12) := box27686_4_gram887_leftRows.map Grid.ofRows
private theorem box27686_4_gram887_left_eq : splitChild? row27686Orientation.signs box27686_4_gram871_right 0 0 1 7 (-34236928158324) false = box27686_4_gram887_left := by decide +kernel

private def box27686_4_gram887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram871_right 0 0 1 7 (-34236928158324) true).map Grid.toRows)
private def box27686_4_gram887_right : Option (Grid 12) := box27686_4_gram887_rightRows.map Grid.ofRows
private theorem box27686_4_gram887_right_eq : splitChild? row27686Orientation.signs box27686_4_gram871_right 0 0 1 7 (-34236928158324) true = box27686_4_gram887_right := by decide +kernel

private def box27686_4_gram888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram887_left.bind (run row27686Orientation.signs 24 0xb183b39898408471b08384a1a4808490a0814081a0518490984084a7a0738073504387a175a1a471a371437187317031))).map Grid.toRows)
private def box27686_4_gram888_run0 : Option (Grid 12) := box27686_4_gram888_run0Rows.map Grid.ofRows
private theorem box27686_4_gram888_run0_eq : (box27686_4_gram887_left.bind (run row27686Orientation.signs 24 0xb183b39898408471b08384a1a4808490a0814081a0518490984084a7a0738073504387a175a1a471a371437187317031)) = box27686_4_gram888_run0 := by decide +kernel

private theorem box27686_4_gram888_run : box27686_4_gram887_left.bind (run row27686Orientation.signs 24 0xb183b39898408471b08384a1a4808490a0814081a0518490984084a7a0738073504387a175a1a471a371437187317031) = box27686_4_gram888_run0 :=
  box27686_4_gram888_run0_eq

private def box27686_4_gram888_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram888_run0 0 0 3 7 (119986965263617) false).map Grid.toRows)
private def box27686_4_gram888_left : Option (Grid 12) := box27686_4_gram888_leftRows.map Grid.ofRows
private theorem box27686_4_gram888_left_eq : splitChild? row27686Orientation.signs box27686_4_gram888_run0 0 0 3 7 (119986965263617) false = box27686_4_gram888_left := by decide +kernel

private def box27686_4_gram888_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram888_run0 0 0 3 7 (119986965263617) true).map Grid.toRows)
private def box27686_4_gram888_right : Option (Grid 12) := box27686_4_gram888_rightRows.map Grid.ofRows
private theorem box27686_4_gram888_right_eq : splitChild? row27686Orientation.signs box27686_4_gram888_run0 0 0 3 7 (119986965263617) true = box27686_4_gram888_right := by decide +kernel

private def box27686_4_gram889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram888_left.bind (run row27686Orientation.signs 32 0x52b6b562b281b571827152712180b19882a7b1977194917481939783918382738173807387a1b781973187319840b1849174b7938193978391738173807387a140818471874184909174978381738073))).map Grid.toRows)
private def box27686_4_gram889_run0 : Option (Grid 12) := box27686_4_gram889_run0Rows.map Grid.ofRows
private theorem box27686_4_gram889_run0_eq : (box27686_4_gram888_left.bind (run row27686Orientation.signs 32 0x52b6b562b281b571827152712180b19882a7b1977194917481939783918382738173807387a1b781973187319840b1849174b7938193978391738173807387a140818471874184909174978381738073)) = box27686_4_gram889_run0 := by decide +kernel

private def box27686_4_gram889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram889_run0.bind (run row27686Orientation.signs 8 0x52b6b562b281b571827152712180b198))).map Grid.toRows)
private def box27686_4_gram889_run32 : Option (Grid 12) := box27686_4_gram889_run32Rows.map Grid.ofRows
private theorem box27686_4_gram889_run32_eq : (box27686_4_gram889_run0.bind (run row27686Orientation.signs 8 0x52b6b562b281b571827152712180b198)) = box27686_4_gram889_run32 := by decide +kernel

private theorem box27686_4_gram889_run : box27686_4_gram888_left.bind (run row27686Orientation.signs 40 0x52b6b562b281b571827152712180b19882a7b1977194917481939783918382738173807387a1b781973187319840b1849174b7938193978391738173807387a140818471874184909174978381738073) = box27686_4_gram889_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b562b281b571827152712180b19882a7b1977194917481939783918382738173807387a1b781973187319840b1849174b7938193978391738173807387a140818471874184909174978381738073 box27686_4_gram889_run0_eq (box27686_4_gram889_run32_eq)

def box27686_4_gram889 : Tree 12 := .close 40 0x52b6b562b281b571827152712180b19882a7b1977194917481939783918382738173807387a1b781973187319840b1849174b7938193978391738173807387a140818471874184909174978381738073
private theorem box27686_4_gram889_checked : box27686_4_gram889.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram888_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram889_run (by decide +kernel)

private def box27686_4_gram890_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram888_right.bind (run row27686Orientation.signs 32 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b2818271873160218490218098406120b197917481939783918381738073607287a1b781708140818471a271827197319031218082a79174b793b19397839183827391738173807387317031))).map Grid.toRows)
private def box27686_4_gram890_run0 : Option (Grid 12) := box27686_4_gram890_run0Rows.map Grid.ofRows
private theorem box27686_4_gram890_run0_eq : (box27686_4_gram888_right.bind (run row27686Orientation.signs 32 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b2818271873160218490218098406120b197917481939783918381738073607287a1b781708140818471a271827197319031218082a79174b793b19397839183827391738173807387317031)) = box27686_4_gram890_run0 := by decide +kernel

private def box27686_4_gram890_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram890_run0.bind (run row27686Orientation.signs 28 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b28182718731602184902180))).map Grid.toRows)
private def box27686_4_gram890_run32 : Option (Grid 12) := box27686_4_gram890_run32Rows.map Grid.ofRows
private theorem box27686_4_gram890_run32_eq : (box27686_4_gram890_run0.bind (run row27686Orientation.signs 28 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b28182718731602184902180)) = box27686_4_gram890_run32 := by decide +kernel

private theorem box27686_4_gram890_run : box27686_4_gram888_right.bind (run row27686Orientation.signs 60 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b2818271873160218490218098406120b197917481939783918381738073607287a1b781708140818471a271827197319031218082a79174b793b19397839183827391738173807387317031) = box27686_4_gram890_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b2818271873160218490218098406120b197917481939783918381738073607287a1b781708140818471a271827197319031218082a79174b793b19397839183827391738173807387317031 box27686_4_gram890_run0_eq (box27686_4_gram890_run32_eq)

def box27686_4_gram890 : Tree 12 := .close 60 0xb871b721b18021808240b198b09884a782a742a7b197a4877184917481749783918381738073b06287a1b781b2818271873160218490218098406120b197917481939783918381738073607287a1b781708140818471a271827197319031218082a79174b793b19397839183827391738173807387317031
private theorem box27686_4_gram890_checked : box27686_4_gram890.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram888_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram890_run (by decide +kernel)

def box27686_4_gram888 : Tree 12 := .split 24 0xb183b39898408471b08384a1a4808490a0814081a0518490984084a7a0738073504387a175a1a471a371437187317031 3 7 (119986965263617) box27686_4_gram889 box27686_4_gram890
private theorem box27686_4_gram888_checked : box27686_4_gram888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram887_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram888_run box27686_4_gram888_left_eq box27686_4_gram888_right_eq box27686_4_gram889_checked box27686_4_gram890_checked

private def box27686_4_gram891_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram887_right.bind (run row27686Orientation.signs 4 0xa273327075a17031))).map Grid.toRows)
private def box27686_4_gram891_run0 : Option (Grid 12) := box27686_4_gram891_run0Rows.map Grid.ofRows
private theorem box27686_4_gram891_run0_eq : (box27686_4_gram887_right.bind (run row27686Orientation.signs 4 0xa273327075a17031)) = box27686_4_gram891_run0 := by decide +kernel

private theorem box27686_4_gram891_run : box27686_4_gram887_right.bind (run row27686Orientation.signs 4 0xa273327075a17031) = box27686_4_gram891_run0 :=
  box27686_4_gram891_run0_eq

private def box27686_4_gram891_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram891_run0 0 0 3 7 (119986965263617) false).map Grid.toRows)
private def box27686_4_gram891_left : Option (Grid 12) := box27686_4_gram891_leftRows.map Grid.ofRows
private theorem box27686_4_gram891_left_eq : splitChild? row27686Orientation.signs box27686_4_gram891_run0 0 0 3 7 (119986965263617) false = box27686_4_gram891_left := by decide +kernel

private def box27686_4_gram891_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram891_run0 0 0 3 7 (119986965263617) true).map Grid.toRows)
private def box27686_4_gram891_right : Option (Grid 12) := box27686_4_gram891_rightRows.map Grid.ofRows
private theorem box27686_4_gram891_right_eq : splitChild? row27686Orientation.signs box27686_4_gram891_run0 0 0 3 7 (119986965263617) true = box27686_4_gram891_right := by decide +kernel

private def box27686_4_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram891_left.bind (run row27686Orientation.signs 5 0xa2732173327092307031))).map Grid.toRows)
private def box27686_4_gram892_run0 : Option (Grid 12) := box27686_4_gram892_run0Rows.map Grid.ofRows
private theorem box27686_4_gram892_run0_eq : (box27686_4_gram891_left.bind (run row27686Orientation.signs 5 0xa2732173327092307031)) = box27686_4_gram892_run0 := by decide +kernel

private theorem box27686_4_gram892_run : box27686_4_gram891_left.bind (run row27686Orientation.signs 5 0xa2732173327092307031) = box27686_4_gram892_run0 :=
  box27686_4_gram892_run0_eq

private def box27686_4_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram892_run0 0 0 1 10 (98422629978492) false).map Grid.toRows)
private def box27686_4_gram892_left : Option (Grid 12) := box27686_4_gram892_leftRows.map Grid.ofRows
private theorem box27686_4_gram892_left_eq : splitChild? row27686Orientation.signs box27686_4_gram892_run0 0 0 1 10 (98422629978492) false = box27686_4_gram892_left := by decide +kernel

private def box27686_4_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram892_run0 0 0 1 10 (98422629978492) true).map Grid.toRows)
private def box27686_4_gram892_right : Option (Grid 12) := box27686_4_gram892_rightRows.map Grid.ofRows
private theorem box27686_4_gram892_right_eq : splitChild? row27686Orientation.signs box27686_4_gram892_run0 0 0 1 10 (98422629978492) true = box27686_4_gram892_right := by decide +kernel

private def box27686_4_gram893_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram892_left.bind (run row27686Orientation.signs 7 0x40518173507387a175a154a1a471))).map Grid.toRows)
private def box27686_4_gram893_run0 : Option (Grid 12) := box27686_4_gram893_run0Rows.map Grid.ofRows
private theorem box27686_4_gram893_run0_eq : (box27686_4_gram892_left.bind (run row27686Orientation.signs 7 0x40518173507387a175a154a1a471)) = box27686_4_gram893_run0 := by decide +kernel

private theorem box27686_4_gram893_run : box27686_4_gram892_left.bind (run row27686Orientation.signs 7 0x40518173507387a175a154a1a471) = box27686_4_gram893_run0 :=
  box27686_4_gram893_run0_eq

private def box27686_4_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram893_run0 0 0 1 7 (-24995229041105) false).map Grid.toRows)
private def box27686_4_gram893_left : Option (Grid 12) := box27686_4_gram893_leftRows.map Grid.ofRows
private theorem box27686_4_gram893_left_eq : splitChild? row27686Orientation.signs box27686_4_gram893_run0 0 0 1 7 (-24995229041105) false = box27686_4_gram893_left := by decide +kernel

private def box27686_4_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram893_run0 0 0 1 7 (-24995229041105) true).map Grid.toRows)
private def box27686_4_gram893_right : Option (Grid 12) := box27686_4_gram893_rightRows.map Grid.ofRows
private theorem box27686_4_gram893_right_eq : splitChild? row27686Orientation.signs box27686_4_gram893_run0 0 0 1 7 (-24995229041105) true = box27686_4_gram893_right := by decide +kernel

private def box27686_4_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram893_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a084909830632043a78173a07380739143a072607287a175a154a1a471a37163714371a2717031))).map Grid.toRows)
private def box27686_4_gram894_run0 : Option (Grid 12) := box27686_4_gram894_run0Rows.map Grid.ofRows
private theorem box27686_4_gram894_run0_eq : (box27686_4_gram893_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a084909830632043a78173a07380739143a072607287a175a154a1a471a37163714371a2717031)) = box27686_4_gram894_run0 := by decide +kernel

private def box27686_4_gram894_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram894_run0.bind (run row27686Orientation.signs 18 0x7680762086b960a996b8a685967292a0a980a94098408640978380739753645364726072))).map Grid.toRows)
private def box27686_4_gram894_run32 : Option (Grid 12) := box27686_4_gram894_run32Rows.map Grid.ofRows
private theorem box27686_4_gram894_run32_eq : (box27686_4_gram894_run0.bind (run row27686Orientation.signs 18 0x7680762086b960a996b8a685967292a0a980a94098408640978380739753645364726072)) = box27686_4_gram894_run32 := by decide +kernel

private theorem box27686_4_gram894_run : box27686_4_gram893_left.bind (run row27686Orientation.signs 50 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a084909830632043a78173a07380739143a072607287a175a154a1a471a37163714371a2717031) = box27686_4_gram894_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a084909830632043a78173a07380739143a072607287a175a154a1a471a37163714371a2717031 box27686_4_gram894_run0_eq (box27686_4_gram894_run32_eq)

def box27686_4_gram894 : Tree 12 := .close 50 0x7680762086b960a996b8a685967292a0a980a9409840864097838073975364536472607287a142a140818571847154715371a27176519541854184a021a084909830632043a78173a07380739143a072607287a175a154a1a471a37163714371a2717031
private theorem box27686_4_gram894_checked : box27686_4_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram893_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram894_run (by decide +kernel)

private def box27686_4_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram893_right.bind (run row27686Orientation.signs 25 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a271213032a721a775a1a371a271))).map Grid.toRows)
private def box27686_4_gram895_run0 : Option (Grid 12) := box27686_4_gram895_run0Rows.map Grid.ofRows
private theorem box27686_4_gram895_run0_eq : (box27686_4_gram893_right.bind (run row27686Orientation.signs 25 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a271213032a721a775a1a371a271)) = box27686_4_gram895_run0 := by decide +kernel

private theorem box27686_4_gram895_run : box27686_4_gram893_right.bind (run row27686Orientation.signs 25 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a271213032a721a775a1a371a271) = box27686_4_gram895_run0 :=
  box27686_4_gram895_run0_eq

def box27686_4_gram895 : Tree 12 := .close 25 0x8176617576212130321021a761a5a653635252a1a271527121306320321021a760725371a271213032a721a775a1a371a271
private theorem box27686_4_gram895_checked : box27686_4_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram893_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram895_run (by decide +kernel)

def box27686_4_gram893 : Tree 12 := .split 7 0x40518173507387a175a154a1a471 1 7 (-24995229041105) box27686_4_gram894 box27686_4_gram895
private theorem box27686_4_gram893_checked : box27686_4_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram893_run box27686_4_gram893_left_eq box27686_4_gram893_right_eq box27686_4_gram894_checked box27686_4_gram895_checked

private def box27686_4_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram892_right.bind (run row27686Orientation.signs 28 0x8176617587a3a372a27176212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371))).map Grid.toRows)
private def box27686_4_gram896_run0 : Option (Grid 12) := box27686_4_gram896_run0Rows.map Grid.ofRows
private theorem box27686_4_gram896_run0_eq : (box27686_4_gram892_right.bind (run row27686Orientation.signs 28 0x8176617587a3a372a27176212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371)) = box27686_4_gram896_run0 := by decide +kernel

private theorem box27686_4_gram896_run : box27686_4_gram892_right.bind (run row27686Orientation.signs 28 0x8176617587a3a372a27176212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371) = box27686_4_gram896_run0 :=
  box27686_4_gram896_run0_eq

def box27686_4_gram896 : Tree 12 := .close 28 0x8176617587a3a372a27176212130321032a721a761a5a271a621a3212130321021a7615252a1a2712130321021a7a271213032a775a1a371
private theorem box27686_4_gram896_checked : box27686_4_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram892_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram896_run (by decide +kernel)

def box27686_4_gram892 : Tree 12 := .split 5 0xa2732173327092307031 1 10 (98422629978492) box27686_4_gram893 box27686_4_gram896
private theorem box27686_4_gram892_checked : box27686_4_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram891_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram892_run box27686_4_gram892_left_eq box27686_4_gram892_right_eq box27686_4_gram893_checked box27686_4_gram896_checked

private def box27686_4_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram891_right.bind (run row27686Orientation.signs 32 0x96b898b6967586719571762196b886a561a59143a62161a59783a621983021306120321021a78571a2712130321021a7807387a1a27195412130321021a7a271213032a76072a371437187317031))).map Grid.toRows)
private def box27686_4_gram897_run0 : Option (Grid 12) := box27686_4_gram897_run0Rows.map Grid.ofRows
private theorem box27686_4_gram897_run0_eq : (box27686_4_gram891_right.bind (run row27686Orientation.signs 32 0x96b898b6967586719571762196b886a561a59143a62161a59783a621983021306120321021a78571a2712130321021a7807387a1a27195412130321021a7a271213032a76072a371437187317031)) = box27686_4_gram897_run0 := by decide +kernel

private def box27686_4_gram897_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram897_run0.bind (run row27686Orientation.signs 7 0x96b898b6967586719571762196b8))).map Grid.toRows)
private def box27686_4_gram897_run32 : Option (Grid 12) := box27686_4_gram897_run32Rows.map Grid.ofRows
private theorem box27686_4_gram897_run32_eq : (box27686_4_gram897_run0.bind (run row27686Orientation.signs 7 0x96b898b6967586719571762196b8)) = box27686_4_gram897_run32 := by decide +kernel

private theorem box27686_4_gram897_run : box27686_4_gram891_right.bind (run row27686Orientation.signs 39 0x96b898b6967586719571762196b886a561a59143a62161a59783a621983021306120321021a78571a2712130321021a7807387a1a27195412130321021a7a271213032a76072a371437187317031) = box27686_4_gram897_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x96b898b6967586719571762196b886a561a59143a62161a59783a621983021306120321021a78571a2712130321021a7807387a1a27195412130321021a7a271213032a76072a371437187317031 box27686_4_gram897_run0_eq (box27686_4_gram897_run32_eq)

def box27686_4_gram897 : Tree 12 := .close 39 0x96b898b6967586719571762196b886a561a59143a62161a59783a621983021306120321021a78571a2712130321021a7807387a1a27195412130321021a7a271213032a76072a371437187317031
private theorem box27686_4_gram897_checked : box27686_4_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram891_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram897_run (by decide +kernel)

def box27686_4_gram891 : Tree 12 := .split 4 0xa273327075a17031 3 7 (119986965263617) box27686_4_gram892 box27686_4_gram897
private theorem box27686_4_gram891_checked : box27686_4_gram891.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram887_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram891_run box27686_4_gram891_left_eq box27686_4_gram891_right_eq box27686_4_gram892_checked box27686_4_gram897_checked

def box27686_4_gram887 : Tree 12 := .split 0 0x0 1 7 (-34236928158324) box27686_4_gram888 box27686_4_gram891
theorem box27686_4_gram887_checked : box27686_4_gram887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram887_run box27686_4_gram887_left_eq box27686_4_gram887_right_eq box27686_4_gram888_checked box27686_4_gram891_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
