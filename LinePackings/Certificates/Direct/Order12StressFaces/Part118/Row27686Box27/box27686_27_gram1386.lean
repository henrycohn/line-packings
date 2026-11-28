module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1385_left.bind (run row27686Orientation.signs 2 0xa08787a1))).map Grid.toRows)
private def box27686_27_gram1386_run0 : Option (Grid 12) := box27686_27_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1386_run0_eq : (box27686_27_gram1385_left.bind (run row27686Orientation.signs 2 0xa08787a1)) = box27686_27_gram1386_run0 := by decide +kernel

private theorem box27686_27_gram1386_run : box27686_27_gram1385_left.bind (run row27686Orientation.signs 2 0xa08787a1) = box27686_27_gram1386_run0 :=
  box27686_27_gram1386_run0_eq

private def box27686_27_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1386_run0 0 0 1 7 (-49518752509487) false).map Grid.toRows)
private def box27686_27_gram1386_left : Option (Grid 12) := box27686_27_gram1386_leftRows.map Grid.ofRows
private theorem box27686_27_gram1386_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1386_run0 0 0 1 7 (-49518752509487) false = box27686_27_gram1386_left := by decide +kernel

private def box27686_27_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1386_run0 0 0 1 7 (-49518752509487) true).map Grid.toRows)
private def box27686_27_gram1386_right : Option (Grid 12) := box27686_27_gram1386_rightRows.map Grid.ofRows
private theorem box27686_27_gram1386_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1386_run0 0 0 1 7 (-49518752509487) true = box27686_27_gram1386_right := by decide +kernel

private def box27686_27_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1386_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031))).map Grid.toRows)
private def box27686_27_gram1387_run0 : Option (Grid 12) := box27686_27_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1387_run0_eq : (box27686_27_gram1386_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031)) = box27686_27_gram1387_run0 := by decide +kernel

private theorem box27686_27_gram1387_run : box27686_27_gram1386_left.bind (run row27686Orientation.signs 13 0x8174817387a18490984084a771838173807387a1a47187317031) = box27686_27_gram1387_run0 :=
  box27686_27_gram1387_run0_eq

def box27686_27_gram1387 : Tree 12 := .close 13 0x8174817387a18490984084a771838173807387a1a47187317031
private theorem box27686_27_gram1387_checked : box27686_27_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1386_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1387_run (by decide +kernel)

private def box27686_27_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1386_right.bind (run row27686Orientation.signs 3 0x87a175a17031))).map Grid.toRows)
private def box27686_27_gram1388_run0 : Option (Grid 12) := box27686_27_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1388_run0_eq : (box27686_27_gram1386_right.bind (run row27686Orientation.signs 3 0x87a175a17031)) = box27686_27_gram1388_run0 := by decide +kernel

private theorem box27686_27_gram1388_run : box27686_27_gram1386_right.bind (run row27686Orientation.signs 3 0x87a175a17031) = box27686_27_gram1388_run0 :=
  box27686_27_gram1388_run0_eq

private def box27686_27_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1388_run0 0 0 3 7 (102968586979595) false).map Grid.toRows)
private def box27686_27_gram1388_left : Option (Grid 12) := box27686_27_gram1388_leftRows.map Grid.ofRows
private theorem box27686_27_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1388_run0 0 0 3 7 (102968586979595) false = box27686_27_gram1388_left := by decide +kernel

private def box27686_27_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1388_run0 0 0 3 7 (102968586979595) true).map Grid.toRows)
private def box27686_27_gram1388_right : Option (Grid 12) := box27686_27_gram1388_rightRows.map Grid.ofRows
private theorem box27686_27_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1388_run0 0 0 3 7 (102968586979595) true = box27686_27_gram1388_right := by decide +kernel

private def box27686_27_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1388_left.bind (run row27686Orientation.signs 23 0x63724081903184909183b0838473817387a1918032709830b3a89287b78382738173807376536372a37170313270))).map Grid.toRows)
private def box27686_27_gram1389_run0 : Option (Grid 12) := box27686_27_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1389_run0_eq : (box27686_27_gram1388_left.bind (run row27686Orientation.signs 23 0x63724081903184909183b0838473817387a1918032709830b3a89287b78382738173807376536372a37170313270)) = box27686_27_gram1389_run0 := by decide +kernel

private theorem box27686_27_gram1389_run : box27686_27_gram1388_left.bind (run row27686Orientation.signs 23 0x63724081903184909183b0838473817387a1918032709830b3a89287b78382738173807376536372a37170313270) = box27686_27_gram1389_run0 :=
  box27686_27_gram1389_run0_eq

private def box27686_27_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1389_run0 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1389_left : Option (Grid 12) := box27686_27_gram1389_leftRows.map Grid.ofRows
private theorem box27686_27_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1389_run0 0 0 1 10 (39525703556789) false = box27686_27_gram1389_left := by decide +kernel

private def box27686_27_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1389_run0 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1389_right : Option (Grid 12) := box27686_27_gram1389_rightRows.map Grid.ofRows
private theorem box27686_27_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1389_run0 0 0 1 10 (39525703556789) true = box27686_27_gram1389_right := by decide +kernel

private def box27686_27_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1389_left.bind (run row27686Orientation.signs 15 0x849063706072708140819031918381738073765387a175a184a1a471a451))).map Grid.toRows)
private def box27686_27_gram1390_run0 : Option (Grid 12) := box27686_27_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1390_run0_eq : (box27686_27_gram1389_left.bind (run row27686Orientation.signs 15 0x849063706072708140819031918381738073765387a175a184a1a471a451)) = box27686_27_gram1390_run0 := by decide +kernel

private theorem box27686_27_gram1390_run : box27686_27_gram1389_left.bind (run row27686Orientation.signs 15 0x849063706072708140819031918381738073765387a175a184a1a471a451) = box27686_27_gram1390_run0 :=
  box27686_27_gram1390_run0_eq

private def box27686_27_gram1390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1390_run0 0 0 1 7 (-38874418623846) false).map Grid.toRows)
private def box27686_27_gram1390_left : Option (Grid 12) := box27686_27_gram1390_leftRows.map Grid.ofRows
private theorem box27686_27_gram1390_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1390_run0 0 0 1 7 (-38874418623846) false = box27686_27_gram1390_left := by decide +kernel

private def box27686_27_gram1390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1390_run0 0 0 1 7 (-38874418623846) true).map Grid.toRows)
private def box27686_27_gram1390_right : Option (Grid 12) := box27686_27_gram1390_rightRows.map Grid.ofRows
private theorem box27686_27_gram1390_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1390_run0 0 0 1 7 (-38874418623846) true = box27686_27_gram1390_right := by decide +kernel

private def box27686_27_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1390_left.bind (run row27686Orientation.signs 4 0x8174817387a18741))).map Grid.toRows)
private def box27686_27_gram1391_run0 : Option (Grid 12) := box27686_27_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1391_run0_eq : (box27686_27_gram1390_left.bind (run row27686Orientation.signs 4 0x8174817387a18741)) = box27686_27_gram1391_run0 := by decide +kernel

private theorem box27686_27_gram1391_run : box27686_27_gram1390_left.bind (run row27686Orientation.signs 4 0x8174817387a18741) = box27686_27_gram1391_run0 :=
  box27686_27_gram1391_run0_eq

def box27686_27_gram1391 : Tree 12 := .close 4 0x8174817387a18741
private theorem box27686_27_gram1391_checked : box27686_27_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1390_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1391_run (by decide +kernel)

private def box27686_27_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1390_right.bind (run row27686Orientation.signs 32 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5857382735273a65387a184a182a170815371a4518541754184906370327098408640608764a581738073a6537653607287a175a154a1a471a371537175417031))).map Grid.toRows)
private def box27686_27_gram1392_run0 : Option (Grid 12) := box27686_27_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1392_run0_eq : (box27686_27_gram1390_right.bind (run row27686Orientation.signs 32 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5857382735273a65387a184a182a170815371a4518541754184906370327098408640608764a581738073a6537653607287a175a154a1a471a371537175417031)) = box27686_27_gram1392_run0 := by decide +kernel

private def box27686_27_gram1392_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1392_run0.bind (run row27686Orientation.signs 18 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5))).map Grid.toRows)
private def box27686_27_gram1392_run32 : Option (Grid 12) := box27686_27_gram1392_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1392_run32_eq : (box27686_27_gram1392_run0.bind (run row27686Orientation.signs 18 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5)) = box27686_27_gram1392_run32 := by decide +kernel

private theorem box27686_27_gram1392_run : box27686_27_gram1390_right.bind (run row27686Orientation.signs 50 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5857382735273a65387a184a182a170815371a4518541754184906370327098408640608764a581738073a6537653607287a175a154a1a471a371537175417031) = box27686_27_gram1392_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5857382735273a65387a184a182a170815371a4518541754184906370327098408640608764a581738073a6537653607287a175a154a1a471a371537175417031 box27686_27_gram1392_run0_eq (box27686_27_gram1392_run32_eq)

def box27686_27_gram1392 : Tree 12 := .close 50 0x108381a28072a271213032103287218782b6b2852173b253854132708640b398b58664a5857382735273a65387a184a182a170815371a4518541754184906370327098408640608764a581738073a6537653607287a175a154a1a471a371537175417031
private theorem box27686_27_gram1392_checked : box27686_27_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1390_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1392_run (by decide +kernel)

def box27686_27_gram1390 : Tree 12 := .split 15 0x849063706072708140819031918381738073765387a175a184a1a471a451 1 7 (-38874418623846) box27686_27_gram1391 box27686_27_gram1392
private theorem box27686_27_gram1390_checked : box27686_27_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1389_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1390_run box27686_27_gram1390_left_eq box27686_27_gram1390_right_eq box27686_27_gram1391_checked box27686_27_gram1392_checked

private def box27686_27_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1389_right.bind (run row27686Orientation.signs 12 0x8490408184a198319031918384738173807387a1a4714390))).map Grid.toRows)
private def box27686_27_gram1393_run0 : Option (Grid 12) := box27686_27_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1393_run0_eq : (box27686_27_gram1389_right.bind (run row27686Orientation.signs 12 0x8490408184a198319031918384738173807387a1a4714390)) = box27686_27_gram1393_run0 := by decide +kernel

private theorem box27686_27_gram1393_run : box27686_27_gram1389_right.bind (run row27686Orientation.signs 12 0x8490408184a198319031918384738173807387a1a4714390) = box27686_27_gram1393_run0 :=
  box27686_27_gram1393_run0_eq

private def box27686_27_gram1393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1393_run0 0 0 1 7 (-38874418623846) false).map Grid.toRows)
private def box27686_27_gram1393_left : Option (Grid 12) := box27686_27_gram1393_leftRows.map Grid.ofRows
private theorem box27686_27_gram1393_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1393_run0 0 0 1 7 (-38874418623846) false = box27686_27_gram1393_left := by decide +kernel

private def box27686_27_gram1393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1393_run0 0 0 1 7 (-38874418623846) true).map Grid.toRows)
private def box27686_27_gram1393_right : Option (Grid 12) := box27686_27_gram1393_rightRows.map Grid.ofRows
private theorem box27686_27_gram1393_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1393_run0 0 0 1 7 (-38874418623846) true = box27686_27_gram1393_right := by decide +kernel

private def box27686_27_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1393_left.bind (run row27686Orientation.signs 20 0x917497839183817387a19871974187418490984091748174978391838173807387a184a1a4717031))).map Grid.toRows)
private def box27686_27_gram1394_run0 : Option (Grid 12) := box27686_27_gram1394_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1394_run0_eq : (box27686_27_gram1393_left.bind (run row27686Orientation.signs 20 0x917497839183817387a19871974187418490984091748174978391838173807387a184a1a4717031)) = box27686_27_gram1394_run0 := by decide +kernel

private theorem box27686_27_gram1394_run : box27686_27_gram1393_left.bind (run row27686Orientation.signs 20 0x917497839183817387a19871974187418490984091748174978391838173807387a184a1a4717031) = box27686_27_gram1394_run0 :=
  box27686_27_gram1394_run0_eq

def box27686_27_gram1394 : Tree 12 := .close 20 0x917497839183817387a19871974187418490984091748174978391838173807387a184a1a4717031
private theorem box27686_27_gram1394_checked : box27686_27_gram1394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1393_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1394_run (by decide +kernel)

private def box27686_27_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1393_right.bind (run row27686Orientation.signs 32 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640b098608764a5765387a185a184a14081a2716370217380736073a65376538571547163715371637032706175918381737653607287a175a184a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1395_run0 : Option (Grid 12) := box27686_27_gram1395_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1395_run0_eq : (box27686_27_gram1393_right.bind (run row27686Orientation.signs 32 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640b098608764a5765387a185a184a14081a2716370217380736073a65376538571547163715371637032706175918381737653607287a175a184a1a471a3717031)) = box27686_27_gram1395_run0 := by decide +kernel

private def box27686_27_gram1395_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1395_run0.bind (run row27686Orientation.signs 26 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640))).map Grid.toRows)
private def box27686_27_gram1395_run32 : Option (Grid 12) := box27686_27_gram1395_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1395_run32_eq : (box27686_27_gram1395_run0.bind (run row27686Orientation.signs 26 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640)) = box27686_27_gram1395_run32 := by decide +kernel

private theorem box27686_27_gram1395_run : box27686_27_gram1393_right.bind (run row27686Orientation.signs 58 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640b098608764a5765387a185a184a14081a2716370217380736073a65376538571547163715371637032706175918381737653607287a175a184a1a471a3717031) = box27686_27_gram1395_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640b098608764a5765387a185a184a14081a2716370217380736073a65376538571547163715371637032706175918381737653607287a175a184a1a471a3717031 box27686_27_gram1395_run0_eq (box27686_27_gram1395_run32_eq)

private def box27686_27_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1395_run32 0 0 3 7 (97080175932041) false).map Grid.toRows)
private def box27686_27_gram1395_left : Option (Grid 12) := box27686_27_gram1395_leftRows.map Grid.ofRows
private theorem box27686_27_gram1395_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1395_run32 0 0 3 7 (97080175932041) false = box27686_27_gram1395_left := by decide +kernel

private def box27686_27_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1395_run32 0 0 3 7 (97080175932041) true).map Grid.toRows)
private def box27686_27_gram1395_right : Option (Grid 12) := box27686_27_gram1395_rightRows.map Grid.ofRows
private theorem box27686_27_gram1395_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1395_run32 0 0 3 7 (97080175932041) true = box27686_27_gram1395_right := by decide +kernel

private def box27686_27_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1395_left.bind (run row27686Orientation.signs 32 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087b58664a591838573527381738073a653763287a184a14081a67198319031849063703270864063a8608764a59183817361738073a65376536072a37153717031))).map Grid.toRows)
private def box27686_27_gram1396_run0 : Option (Grid 12) := box27686_27_gram1396_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1396_run0_eq : (box27686_27_gram1395_left.bind (run row27686Orientation.signs 32 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087b58664a591838573527381738073a653763287a184a14081a67198319031849063703270864063a8608764a59183817361738073a65376536072a37153717031)) = box27686_27_gram1396_run0 := by decide +kernel

private def box27686_27_gram1396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1396_run0.bind (run row27686Orientation.signs 32 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087))).map Grid.toRows)
private def box27686_27_gram1396_run32 : Option (Grid 12) := box27686_27_gram1396_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1396_run32_eq : (box27686_27_gram1396_run0.bind (run row27686Orientation.signs 32 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087)) = box27686_27_gram1396_run32 := by decide +kernel

private def box27686_27_gram1396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1396_run32.bind (run row27686Orientation.signs 4 0x90b898b680737082))).map Grid.toRows)
private def box27686_27_gram1396_run64 : Option (Grid 12) := box27686_27_gram1396_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1396_run64_eq : (box27686_27_gram1396_run32.bind (run row27686Orientation.signs 4 0x90b898b680737082)) = box27686_27_gram1396_run64 := by decide +kernel

private theorem box27686_27_gram1396_run : box27686_27_gram1395_left.bind (run row27686Orientation.signs 68 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087b58664a591838573527381738073a653763287a184a14081a67198319031849063703270864063a8608764a59183817361738073a65376536072a37153717031) = box27686_27_gram1396_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087b58664a591838573527381738073a653763287a184a14081a67198319031849063703270864063a8608764a59183817361738073a65376536072a37153717031 box27686_27_gram1396_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087 box27686_27_gram1396_run32_eq (box27686_27_gram1396_run64_eq))

def box27686_27_gram1396 : Tree 12 := .close 68 0x90b898b6807370828072b06287a19831872121809640864096b82187608782b6b28591838573827381738073b253763287a185a140819831903184906490864096b863a8b3986087b58664a591838573527381738073a653763287a184a14081a67198319031849063703270864063a8608764a59183817361738073a65376536072a37153717031
private theorem box27686_27_gram1396_checked : box27686_27_gram1396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1395_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1396_run (by decide +kernel)

private def box27686_27_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1395_right.bind (run row27686Orientation.signs 32 0x98b0b062b2819831b180b098b297b19760879783918382738173217380739253b062763287a182a1b78195419831903192a0b1806370327063a8b098b197b785a9839183857352738173a0738073a371537197317031))).map Grid.toRows)
private def box27686_27_gram1397_run0 : Option (Grid 12) := box27686_27_gram1397_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1397_run0_eq : (box27686_27_gram1395_right.bind (run row27686Orientation.signs 32 0x98b0b062b2819831b180b098b297b19760879783918382738173217380739253b062763287a182a1b78195419831903192a0b1806370327063a8b098b197b785a9839183857352738173a0738073a371537197317031)) = box27686_27_gram1397_run0 := by decide +kernel

private def box27686_27_gram1397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1397_run0.bind (run row27686Orientation.signs 11 0x98b0b062b2819831b180b098b297b197608797839183))).map Grid.toRows)
private def box27686_27_gram1397_run32 : Option (Grid 12) := box27686_27_gram1397_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1397_run32_eq : (box27686_27_gram1397_run0.bind (run row27686Orientation.signs 11 0x98b0b062b2819831b180b098b297b197608797839183)) = box27686_27_gram1397_run32 := by decide +kernel

private theorem box27686_27_gram1397_run : box27686_27_gram1395_right.bind (run row27686Orientation.signs 43 0x98b0b062b2819831b180b098b297b19760879783918382738173217380739253b062763287a182a1b78195419831903192a0b1806370327063a8b098b197b785a9839183857352738173a0738073a371537197317031) = box27686_27_gram1397_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x98b0b062b2819831b180b098b297b19760879783918382738173217380739253b062763287a182a1b78195419831903192a0b1806370327063a8b098b197b785a9839183857352738173a0738073a371537197317031 box27686_27_gram1397_run0_eq (box27686_27_gram1397_run32_eq)

def box27686_27_gram1397 : Tree 12 := .close 43 0x98b0b062b2819831b180b098b297b19760879783918382738173217380739253b062763287a182a1b78195419831903192a0b1806370327063a8b098b197b785a9839183857352738173a0738073a371537197317031
private theorem box27686_27_gram1397_checked : box27686_27_gram1397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1395_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1397_run (by decide +kernel)

def box27686_27_gram1395 : Tree 12 := .split 58 0xa67190318490637086406087b58664a5978391838573817361738073a6537653b781a0814081a671983190318490b18063708640b098608764a5765387a185a184a14081a2716370217380736073a65376538571547163715371637032706175918381737653607287a175a184a1a471a3717031 3 7 (97080175932041) box27686_27_gram1396 box27686_27_gram1397
private theorem box27686_27_gram1395_checked : box27686_27_gram1395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1393_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1395_run box27686_27_gram1395_left_eq box27686_27_gram1395_right_eq box27686_27_gram1396_checked box27686_27_gram1397_checked

def box27686_27_gram1393 : Tree 12 := .split 12 0x8490408184a198319031918384738173807387a1a4714390 1 7 (-38874418623846) box27686_27_gram1394 box27686_27_gram1395
private theorem box27686_27_gram1393_checked : box27686_27_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1389_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1393_run box27686_27_gram1393_left_eq box27686_27_gram1393_right_eq box27686_27_gram1394_checked box27686_27_gram1395_checked

def box27686_27_gram1389 : Tree 12 := .split 23 0x63724081903184909183b0838473817387a1918032709830b3a89287b78382738173807376536372a37170313270 1 10 (39525703556789) box27686_27_gram1390 box27686_27_gram1393
private theorem box27686_27_gram1389_checked : box27686_27_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1388_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1389_run box27686_27_gram1389_left_eq box27686_27_gram1389_right_eq box27686_27_gram1390_checked box27686_27_gram1393_checked

private def box27686_27_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1388_right.bind (run row27686Orientation.signs 32 0x6072b7817081b180b098b084b193b7839183b0838473817321738073637287a1983184903270b3a891837083817380737653914363729871a3714371973170313270))).map Grid.toRows)
private def box27686_27_gram1398_run0 : Option (Grid 12) := box27686_27_gram1398_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1398_run0_eq : (box27686_27_gram1388_right.bind (run row27686Orientation.signs 32 0x6072b7817081b180b098b084b193b7839183b0838473817321738073637287a1983184903270b3a891837083817380737653914363729871a3714371973170313270)) = box27686_27_gram1398_run0 := by decide +kernel

private def box27686_27_gram1398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1398_run0.bind (run row27686Orientation.signs 1 0x6072))).map Grid.toRows)
private def box27686_27_gram1398_run32 : Option (Grid 12) := box27686_27_gram1398_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1398_run32_eq : (box27686_27_gram1398_run0.bind (run row27686Orientation.signs 1 0x6072)) = box27686_27_gram1398_run32 := by decide +kernel

private theorem box27686_27_gram1398_run : box27686_27_gram1388_right.bind (run row27686Orientation.signs 33 0x6072b7817081b180b098b084b193b7839183b0838473817321738073637287a1983184903270b3a891837083817380737653914363729871a3714371973170313270) = box27686_27_gram1398_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x6072b7817081b180b098b084b193b7839183b0838473817321738073637287a1983184903270b3a891837083817380737653914363729871a3714371973170313270 box27686_27_gram1398_run0_eq (box27686_27_gram1398_run32_eq)

private def box27686_27_gram1398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1398_run32 0 0 1 10 (39525703556789) false).map Grid.toRows)
private def box27686_27_gram1398_left : Option (Grid 12) := box27686_27_gram1398_leftRows.map Grid.ofRows
private theorem box27686_27_gram1398_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1398_run32 0 0 1 10 (39525703556789) false = box27686_27_gram1398_left := by decide +kernel

private def box27686_27_gram1398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1398_run32 0 0 1 10 (39525703556789) true).map Grid.toRows)
private def box27686_27_gram1398_right : Option (Grid 12) := box27686_27_gram1398_rightRows.map Grid.ofRows
private theorem box27686_27_gram1398_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1398_run32 0 0 1 10 (39525703556789) true = box27686_27_gram1398_right := by decide +kernel

private def box27686_27_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1398_left.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81a271983121a0b180b098b197608797839183718381737653607287a1b781a0817081ba71a2719831973187319031803170316370b1976087b08497839183718370838173765387a175a14081))).map Grid.toRows)
private def box27686_27_gram1399_run0 : Option (Grid 12) := box27686_27_gram1399_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1399_run0_eq : (box27686_27_gram1398_left.bind (run row27686Orientation.signs 32 0x90b8b062b2a1ba81a271983121a0b180b098b197608797839183718381737653607287a1b781a0817081ba71a2719831973187319031803170316370b1976087b08497839183718370838173765387a175a14081)) = box27686_27_gram1399_run0 := by decide +kernel

private def box27686_27_gram1399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1399_run0.bind (run row27686Orientation.signs 10 0x90b8b062b2a1ba81a271983121a0b180b098b197))).map Grid.toRows)
private def box27686_27_gram1399_run32 : Option (Grid 12) := box27686_27_gram1399_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1399_run32_eq : (box27686_27_gram1399_run0.bind (run row27686Orientation.signs 10 0x90b8b062b2a1ba81a271983121a0b180b098b197)) = box27686_27_gram1399_run32 := by decide +kernel

private theorem box27686_27_gram1399_run : box27686_27_gram1398_left.bind (run row27686Orientation.signs 42 0x90b8b062b2a1ba81a271983121a0b180b098b197608797839183718381737653607287a1b781a0817081ba71a2719831973187319031803170316370b1976087b08497839183718370838173765387a175a14081) = box27686_27_gram1399_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x90b8b062b2a1ba81a271983121a0b180b098b197608797839183718381737653607287a1b781a0817081ba71a2719831973187319031803170316370b1976087b08497839183718370838173765387a175a14081 box27686_27_gram1399_run0_eq (box27686_27_gram1399_run32_eq)

def box27686_27_gram1399 : Tree 12 := .close 42 0x90b8b062b2a1ba81a271983121a0b180b098b197608797839183718381737653607287a1b781a0817081ba71a2719831973187319031803170316370b1976087b08497839183718370838173765387a175a14081
private theorem box27686_27_gram1399_checked : box27686_27_gram1399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1398_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1399_run (by decide +kernel)

private def box27686_27_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1398_right.bind (run row27686Orientation.signs 19 0xb781b197b781b197b183b781a08180318490a980b398b19797839183817387a1408198319031))).map Grid.toRows)
private def box27686_27_gram1400_run0 : Option (Grid 12) := box27686_27_gram1400_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1400_run0_eq : (box27686_27_gram1398_right.bind (run row27686Orientation.signs 19 0xb781b197b781b197b183b781a08180318490a980b398b19797839183817387a1408198319031)) = box27686_27_gram1400_run0 := by decide +kernel

private theorem box27686_27_gram1400_run : box27686_27_gram1398_right.bind (run row27686Orientation.signs 19 0xb781b197b781b197b183b781a08180318490a980b398b19797839183817387a1408198319031) = box27686_27_gram1400_run0 :=
  box27686_27_gram1400_run0_eq

private def box27686_27_gram1400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1400_run0 0 0 1 7 (-38874418623846) false).map Grid.toRows)
private def box27686_27_gram1400_left : Option (Grid 12) := box27686_27_gram1400_leftRows.map Grid.ofRows
private theorem box27686_27_gram1400_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1400_run0 0 0 1 7 (-38874418623846) false = box27686_27_gram1400_left := by decide +kernel

private def box27686_27_gram1400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1400_run0 0 0 1 7 (-38874418623846) true).map Grid.toRows)
private def box27686_27_gram1400_right : Option (Grid 12) := box27686_27_gram1400_rightRows.map Grid.ofRows
private theorem box27686_27_gram1400_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1400_run0 0 0 1 7 (-38874418623846) true = box27686_27_gram1400_right := by decide +kernel

private def box27686_27_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1400_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471))).map Grid.toRows)
private def box27686_27_gram1401_run0 : Option (Grid 12) := box27686_27_gram1401_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1401_run0_eq : (box27686_27_gram1400_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471)) = box27686_27_gram1401_run0 := by decide +kernel

private theorem box27686_27_gram1401_run : box27686_27_gram1400_left.bind (run row27686Orientation.signs 5 0x8174817387a184a1a471) = box27686_27_gram1401_run0 :=
  box27686_27_gram1401_run0_eq

def box27686_27_gram1401 : Tree 12 := .close 5 0x8174817387a184a1a471
private theorem box27686_27_gram1401_checked : box27686_27_gram1401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1400_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1401_run (by decide +kernel)

private def box27686_27_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1400_right.bind (run row27686Orientation.signs 25 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a9839783817387a1ba81b781ba71a971a371a27197317031))).map Grid.toRows)
private def box27686_27_gram1402_run0 : Option (Grid 12) := box27686_27_gram1402_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1402_run0_eq : (box27686_27_gram1400_right.bind (run row27686Orientation.signs 25 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a9839783817387a1ba81b781ba71a971a371a27197317031)) = box27686_27_gram1402_run0 := by decide +kernel

private theorem box27686_27_gram1402_run : box27686_27_gram1400_right.bind (run row27686Orientation.signs 25 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a9839783817387a1ba81b781ba71a971a371a27197317031) = box27686_27_gram1402_run0 :=
  box27686_27_gram1402_run0_eq

def box27686_27_gram1402 : Tree 12 := .close 25 0x80b990b88073b072b2a1ba81b7817081a271983121a0b1a9b197a9839783817387a1ba81b781ba71a971a371a27197317031
private theorem box27686_27_gram1402_checked : box27686_27_gram1402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1400_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1402_run (by decide +kernel)

def box27686_27_gram1400 : Tree 12 := .split 19 0xb781b197b781b197b183b781a08180318490a980b398b19797839183817387a1408198319031 1 7 (-38874418623846) box27686_27_gram1401 box27686_27_gram1402
private theorem box27686_27_gram1400_checked : box27686_27_gram1400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1398_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1400_run box27686_27_gram1400_left_eq box27686_27_gram1400_right_eq box27686_27_gram1401_checked box27686_27_gram1402_checked

def box27686_27_gram1398 : Tree 12 := .split 33 0x6072b7817081b180b098b084b193b7839183b0838473817321738073637287a1983184903270b3a891837083817380737653914363729871a3714371973170313270 1 10 (39525703556789) box27686_27_gram1399 box27686_27_gram1400
private theorem box27686_27_gram1398_checked : box27686_27_gram1398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1388_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1398_run box27686_27_gram1398_left_eq box27686_27_gram1398_right_eq box27686_27_gram1399_checked box27686_27_gram1400_checked

def box27686_27_gram1388 : Tree 12 := .split 3 0x87a175a17031 3 7 (102968586979595) box27686_27_gram1389 box27686_27_gram1398
private theorem box27686_27_gram1388_checked : box27686_27_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1386_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1388_run box27686_27_gram1388_left_eq box27686_27_gram1388_right_eq box27686_27_gram1389_checked box27686_27_gram1398_checked

def box27686_27_gram1386 : Tree 12 := .split 2 0xa08787a1 1 7 (-49518752509487) box27686_27_gram1387 box27686_27_gram1388
theorem box27686_27_gram1386_checked : box27686_27_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1385_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1386_run box27686_27_gram1386_left_eq box27686_27_gram1386_right_eq box27686_27_gram1387_checked box27686_27_gram1388_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
