module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box31.Bounds

/-! # Gram checks for row 30328 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_31_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram389_left.bind (run row30328Orientation.signs 3 0x637232707250))).map Grid.toRows)
private def box30328_31_gram390_run0 : Option (Grid 12) := box30328_31_gram390_run0Rows.map Grid.ofRows
private theorem box30328_31_gram390_run0_eq : (box30328_31_gram389_left.bind (run row30328Orientation.signs 3 0x637232707250)) = box30328_31_gram390_run0 := by decide +kernel

private theorem box30328_31_gram390_run : box30328_31_gram389_left.bind (run row30328Orientation.signs 3 0x637232707250) = box30328_31_gram390_run0 :=
  box30328_31_gram390_run0_eq

private def box30328_31_gram390_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram390_run0 0 0 0 5 (131267027983804) false).map Grid.toRows)
private def box30328_31_gram390_left : Option (Grid 12) := box30328_31_gram390_leftRows.map Grid.ofRows
private theorem box30328_31_gram390_left_eq : splitChild? row30328Orientation.signs box30328_31_gram390_run0 0 0 0 5 (131267027983804) false = box30328_31_gram390_left := by decide +kernel

private def box30328_31_gram390_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram390_run0 0 0 0 5 (131267027983804) true).map Grid.toRows)
private def box30328_31_gram390_right : Option (Grid 12) := box30328_31_gram390_rightRows.map Grid.ofRows
private theorem box30328_31_gram390_right_eq : splitChild? row30328Orientation.signs box30328_31_gram390_run0 0 0 0 5 (131267027983804) true = box30328_31_gram390_right := by decide +kernel

private def box30328_31_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram390_left.bind (run row30328Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30328_31_gram391_run0 : Option (Grid 12) := box30328_31_gram391_run0Rows.map Grid.ofRows
private theorem box30328_31_gram391_run0_eq : (box30328_31_gram390_left.bind (run row30328Orientation.signs 1 0x2150)) = box30328_31_gram391_run0 := by decide +kernel

private theorem box30328_31_gram391_run : box30328_31_gram390_left.bind (run row30328Orientation.signs 1 0x2150) = box30328_31_gram391_run0 :=
  box30328_31_gram391_run0_eq

private def box30328_31_gram391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram391_run0 0 0 0 7 (108857933793623) false).map Grid.toRows)
private def box30328_31_gram391_left : Option (Grid 12) := box30328_31_gram391_leftRows.map Grid.ofRows
private theorem box30328_31_gram391_left_eq : splitChild? row30328Orientation.signs box30328_31_gram391_run0 0 0 0 7 (108857933793623) false = box30328_31_gram391_left := by decide +kernel

private def box30328_31_gram391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram391_run0 0 0 0 7 (108857933793623) true).map Grid.toRows)
private def box30328_31_gram391_right : Option (Grid 12) := box30328_31_gram391_rightRows.map Grid.ofRows
private theorem box30328_31_gram391_right_eq : splitChild? row30328Orientation.signs box30328_31_gram391_run0 0 0 0 7 (108857933793623) true = box30328_31_gram391_right := by decide +kernel

private def box30328_31_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram391_left.bind (run row30328Orientation.signs 9 0xb052b271a05171a5a372a172327072507150))).map Grid.toRows)
private def box30328_31_gram392_run0 : Option (Grid 12) := box30328_31_gram392_run0Rows.map Grid.ofRows
private theorem box30328_31_gram392_run0_eq : (box30328_31_gram391_left.bind (run row30328Orientation.signs 9 0xb052b271a05171a5a372a172327072507150)) = box30328_31_gram392_run0 := by decide +kernel

private theorem box30328_31_gram392_run : box30328_31_gram391_left.bind (run row30328Orientation.signs 9 0xb052b271a05171a5a372a172327072507150) = box30328_31_gram392_run0 :=
  box30328_31_gram392_run0_eq

private def box30328_31_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram392_run0 0 0 5 7 (-199853574764677) false).map Grid.toRows)
private def box30328_31_gram392_left : Option (Grid 12) := box30328_31_gram392_leftRows.map Grid.ofRows
private theorem box30328_31_gram392_left_eq : splitChild? row30328Orientation.signs box30328_31_gram392_run0 0 0 5 7 (-199853574764677) false = box30328_31_gram392_left := by decide +kernel

private def box30328_31_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram392_run0 0 0 5 7 (-199853574764677) true).map Grid.toRows)
private def box30328_31_gram392_right : Option (Grid 12) := box30328_31_gram392_rightRows.map Grid.ofRows
private theorem box30328_31_gram392_right_eq : splitChild? row30328Orientation.signs box30328_31_gram392_run0 0 0 5 7 (-199853574764677) true = box30328_31_gram392_right := by decide +kernel

private def box30328_31_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram392_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram393_run0 : Option (Grid 12) := box30328_31_gram393_run0Rows.map Grid.ofRows
private theorem box30328_31_gram393_run0_eq : (box30328_31_gram392_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram393_run0 := by decide +kernel

private theorem box30328_31_gram393_run : box30328_31_gram392_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram393_run0 :=
  box30328_31_gram393_run0_eq

def box30328_31_gram393 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram393_checked : box30328_31_gram393.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram392_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram393_run (by decide +kernel)

private def box30328_31_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram392_right.bind (run row30328Orientation.signs 7 0xb3a0a8b5a0b571a5b0a5ba756572))).map Grid.toRows)
private def box30328_31_gram394_run0 : Option (Grid 12) := box30328_31_gram394_run0Rows.map Grid.ofRows
private theorem box30328_31_gram394_run0_eq : (box30328_31_gram392_right.bind (run row30328Orientation.signs 7 0xb3a0a8b5a0b571a5b0a5ba756572)) = box30328_31_gram394_run0 := by decide +kernel

private theorem box30328_31_gram394_run : box30328_31_gram392_right.bind (run row30328Orientation.signs 7 0xb3a0a8b5a0b571a5b0a5ba756572) = box30328_31_gram394_run0 :=
  box30328_31_gram394_run0_eq

private def box30328_31_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram394_run0 0 0 0 5 (125664754436259) false).map Grid.toRows)
private def box30328_31_gram394_left : Option (Grid 12) := box30328_31_gram394_leftRows.map Grid.ofRows
private theorem box30328_31_gram394_left_eq : splitChild? row30328Orientation.signs box30328_31_gram394_run0 0 0 0 5 (125664754436259) false = box30328_31_gram394_left := by decide +kernel

private def box30328_31_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram394_run0 0 0 0 5 (125664754436259) true).map Grid.toRows)
private def box30328_31_gram394_right : Option (Grid 12) := box30328_31_gram394_rightRows.map Grid.ofRows
private theorem box30328_31_gram394_right_eq : splitChild? row30328Orientation.signs box30328_31_gram394_run0 0 0 0 5 (125664754436259) true = box30328_31_gram394_right := by decide +kernel

private def box30328_31_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram394_left.bind (run row30328Orientation.signs 16 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a051b2502150))).map Grid.toRows)
private def box30328_31_gram395_run0 : Option (Grid 12) := box30328_31_gram395_run0Rows.map Grid.ofRows
private theorem box30328_31_gram395_run0_eq : (box30328_31_gram394_left.bind (run row30328Orientation.signs 16 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a051b2502150)) = box30328_31_gram395_run0 := by decide +kernel

private theorem box30328_31_gram395_run : box30328_31_gram394_left.bind (run row30328Orientation.signs 16 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a051b2502150) = box30328_31_gram395_run0 :=
  box30328_31_gram395_run0_eq

private def box30328_31_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram395_run0 0 0 0 7 (103255660246078) false).map Grid.toRows)
private def box30328_31_gram395_left : Option (Grid 12) := box30328_31_gram395_leftRows.map Grid.ofRows
private theorem box30328_31_gram395_left_eq : splitChild? row30328Orientation.signs box30328_31_gram395_run0 0 0 0 7 (103255660246078) false = box30328_31_gram395_left := by decide +kernel

private def box30328_31_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram395_run0 0 0 0 7 (103255660246078) true).map Grid.toRows)
private def box30328_31_gram395_right : Option (Grid 12) := box30328_31_gram395_rightRows.map Grid.ofRows
private theorem box30328_31_gram395_right_eq : splitChild? row30328Orientation.signs box30328_31_gram395_run0 0 0 0 7 (103255660246078) true = box30328_31_gram395_right := by decide +kernel

private def box30328_31_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram395_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483a253867287326532a43263b843b882b665838653b41063b88253a3726372403165b086a0b3705320321043b8b073a853a672a372a07260723270317072507120))).map Grid.toRows)
private def box30328_31_gram396_run0 : Option (Grid 12) := box30328_31_gram396_run0Rows.map Grid.ofRows
private theorem box30328_31_gram396_run0_eq : (box30328_31_gram395_left.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483a253867287326532a43263b843b882b665838653b41063b88253a3726372403165b086a0b3705320321043b8b073a853a672a372a07260723270317072507120)) = box30328_31_gram396_run0 := by decide +kernel

private def box30328_31_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram396_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483))).map Grid.toRows)
private def box30328_31_gram396_run32 : Option (Grid 12) := box30328_31_gram396_run32Rows.map Grid.ofRows
private theorem box30328_31_gram396_run32_eq : (box30328_31_gram396_run0.bind (run row30328Orientation.signs 32 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483)) = box30328_31_gram396_run32 := by decide +kernel

private def box30328_31_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram396_run32.bind (run row30328Orientation.signs 4 0xa28442a34263a253))).map Grid.toRows)
private def box30328_31_gram396_run64 : Option (Grid 12) := box30328_31_gram396_run64Rows.map Grid.ofRows
private theorem box30328_31_gram396_run64_eq : (box30328_31_gram396_run32.bind (run row30328Orientation.signs 4 0xa28442a34263a253)) = box30328_31_gram396_run64 := by decide +kernel

private theorem box30328_31_gram396_run : box30328_31_gram395_left.bind (run row30328Orientation.signs 68 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483a253867287326532a43263b843b882b665838653b41063b88253a3726372403165b086a0b3705320321043b8b073a853a672a372a07260723270317072507120) = box30328_31_gram396_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483a253867287326532a43263b843b882b665838653b41063b88253a3726372403165b086a0b3705320321043b8b073a853a672a372a07260723270317072507120 box30328_31_gram396_run0_eq (run_from_eq row30328Orientation.signs 32 4 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483 box30328_31_gram396_run32_eq (box30328_31_gram396_run64_eq))

def box30328_31_gram396 : Tree 12 := .close 68 0xa28442a34263a25343a253824382a3726372a842a832a4326432427164a963b882767263a2538253a4827482538243828672a372a8328732a63276324271423163b8827687657483a253867287326532a43263b843b882b665838653b41063b88253a3726372403165b086a0b3705320321043b8b073a853a672a372a07260723270317072507120
private theorem box30328_31_gram396_checked : box30328_31_gram396.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram395_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram396_run (by decide +kernel)

private def box30328_31_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram395_right.bind (run row30328Orientation.signs 29 0x87608730763063b880b680736073867287626052873263b882b6658386538253637265b086a032108073a8538753607253703170725071507230))).map Grid.toRows)
private def box30328_31_gram397_run0 : Option (Grid 12) := box30328_31_gram397_run0Rows.map Grid.ofRows
private theorem box30328_31_gram397_run0_eq : (box30328_31_gram395_right.bind (run row30328Orientation.signs 29 0x87608730763063b880b680736073867287626052873263b882b6658386538253637265b086a032108073a8538753607253703170725071507230)) = box30328_31_gram397_run0 := by decide +kernel

private theorem box30328_31_gram397_run : box30328_31_gram395_right.bind (run row30328Orientation.signs 29 0x87608730763063b880b680736073867287626052873263b882b6658386538253637265b086a032108073a8538753607253703170725071507230) = box30328_31_gram397_run0 :=
  box30328_31_gram397_run0_eq

def box30328_31_gram397 : Tree 12 := .close 29 0x87608730763063b880b680736073867287626052873263b882b6658386538253637265b086a032108073a8538753607253703170725071507230
private theorem box30328_31_gram397_checked : box30328_31_gram397.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram395_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram397_run (by decide +kernel)

def box30328_31_gram395 : Tree 12 := .split 16 0x82308073875353b731b771a5b370a1503120a0b5b0a5b0524251a051b2502150 0 7 (103255660246078) box30328_31_gram396 box30328_31_gram397
private theorem box30328_31_gram395_checked : box30328_31_gram395.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram394_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram395_run box30328_31_gram395_left_eq box30328_31_gram395_right_eq box30328_31_gram396_checked box30328_31_gram397_checked

private def box30328_31_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram394_right.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b6607386536370652063b86073865363b88653825365b0637063b853b7605286a0b3708230a0b5b0a58073a8538753a6726572a3726172b0526052b271a05153703270725071502150))).map Grid.toRows)
private def box30328_31_gram398_run0 : Option (Grid 12) := box30328_31_gram398_run0Rows.map Grid.ofRows
private theorem box30328_31_gram398_run0_eq : (box30328_31_gram394_right.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b6607386536370652063b86073865363b88653825365b0637063b853b7605286a0b3708230a0b5b0a58073a8538753a6726572a3726172b0526052b271a05153703270725071502150)) = box30328_31_gram398_run0 := by decide +kernel

private def box30328_31_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram398_run0.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b66073865363706520))).map Grid.toRows)
private def box30328_31_gram398_run32 : Option (Grid 12) := box30328_31_gram398_run32Rows.map Grid.ofRows
private theorem box30328_31_gram398_run32_eq : (box30328_31_gram398_run0.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b66073865363706520)) = box30328_31_gram398_run32 := by decide +kernel

private def box30328_31_gram398_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram398_run32.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250))).map Grid.toRows)
private def box30328_31_gram398_run64 : Option (Grid 12) := box30328_31_gram398_run64Rows.map Grid.ofRows
private theorem box30328_31_gram398_run64_eq : (box30328_31_gram398_run32.bind (run row30328Orientation.signs 32 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250)) = box30328_31_gram398_run64 := by decide +kernel

private def box30328_31_gram398_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram398_run64.bind (run row30328Orientation.signs 11 0x60b86587b08787657083807380526052853287508730))).map Grid.toRows)
private def box30328_31_gram398_run96 : Option (Grid 12) := box30328_31_gram398_run96Rows.map Grid.ofRows
private theorem box30328_31_gram398_run96_eq : (box30328_31_gram398_run64.bind (run row30328Orientation.signs 11 0x60b86587b08787657083807380526052853287508730)) = box30328_31_gram398_run96 := by decide +kernel

private theorem box30328_31_gram398_run : box30328_31_gram394_right.bind (run row30328Orientation.signs 107 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b6607386536370652063b86073865363b88653825365b0637063b853b7605286a0b3708230a0b5b0a58073a8538753a6726572a3726172b0526052b271a05153703270725071502150) = box30328_31_gram398_run96 :=
  run_from_eq row30328Orientation.signs 32 75 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b6607386536370652063b86073865363b88653825365b0637063b853b7605286a0b3708230a0b5b0a58073a8538753a6726572a3726172b0526052b271a05153703270725071502150 box30328_31_gram398_run0_eq (run_from_eq row30328Orientation.signs 32 43 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b66073865363706520 box30328_31_gram398_run32_eq (run_from_eq row30328Orientation.signs 32 11 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250 box30328_31_gram398_run64_eq (box30328_31_gram398_run96_eq)))

private def box30328_31_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram398_run96 0 0 5 7 (-194930933322296) false).map Grid.toRows)
private def box30328_31_gram398_left : Option (Grid 12) := box30328_31_gram398_leftRows.map Grid.ofRows
private theorem box30328_31_gram398_left_eq : splitChild? row30328Orientation.signs box30328_31_gram398_run96 0 0 5 7 (-194930933322296) false = box30328_31_gram398_left := by decide +kernel

private def box30328_31_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_31_gram398_run96 0 0 5 7 (-194930933322296) true).map Grid.toRows)
private def box30328_31_gram398_right : Option (Grid 12) := box30328_31_gram398_rightRows.map Grid.ofRows
private theorem box30328_31_gram398_right_eq : splitChild? row30328Orientation.signs box30328_31_gram398_run96 0 0 5 7 (-194930933322296) true = box30328_31_gram398_right := by decide +kernel

private def box30328_31_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram398_left.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_31_gram399_run0 : Option (Grid 12) := box30328_31_gram399_run0Rows.map Grid.ofRows
private theorem box30328_31_gram399_run0_eq : (box30328_31_gram398_left.bind (run row30328Orientation.signs 1 0x6520)) = box30328_31_gram399_run0 := by decide +kernel

private theorem box30328_31_gram399_run : box30328_31_gram398_left.bind (run row30328Orientation.signs 1 0x6520) = box30328_31_gram399_run0 :=
  box30328_31_gram399_run0_eq

def box30328_31_gram399 : Tree 12 := .close 1 0x6520
private theorem box30328_31_gram399_checked : box30328_31_gram399.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram398_left = true :=
  Tree.checkToFrom_close_eq box30328_31_gram399_run (by decide +kernel)

private def box30328_31_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram398_right.bind (run row30328Orientation.signs 1 0x6520))).map Grid.toRows)
private def box30328_31_gram400_run0 : Option (Grid 12) := box30328_31_gram400_run0Rows.map Grid.ofRows
private theorem box30328_31_gram400_run0_eq : (box30328_31_gram398_right.bind (run row30328Orientation.signs 1 0x6520)) = box30328_31_gram400_run0 := by decide +kernel

private theorem box30328_31_gram400_run : box30328_31_gram398_right.bind (run row30328Orientation.signs 1 0x6520) = box30328_31_gram400_run0 :=
  box30328_31_gram400_run0_eq

def box30328_31_gram400 : Tree 12 := .close 1 0x6520
private theorem box30328_31_gram400_checked : box30328_31_gram400.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram398_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram400_run (by decide +kernel)

def box30328_31_gram398 : Tree 12 := .split 107 0x60b86587b0878765708380738052605285328750873065206587827687658073607386538253538280526052853287508730652063b86587827680736073865382535382637280528732321063b88276876531708250873065203176807360738653805287b06370652063b882b6807360738653805287b06370652063b882b66073865380526370652063b882b6607386536370652063b86073865363b88653825365b0637063b853b7605286a0b3708230a0b5b0a58073a8538753a6726572a3726172b0526052b271a05153703270725071502150 5 7 (-194930933322296) box30328_31_gram399 box30328_31_gram400
private theorem box30328_31_gram398_checked : box30328_31_gram398.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram394_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram398_run box30328_31_gram398_left_eq box30328_31_gram398_right_eq box30328_31_gram399_checked box30328_31_gram400_checked

def box30328_31_gram394 : Tree 12 := .split 7 0xb3a0a8b5a0b571a5b0a5ba756572 0 5 (125664754436259) box30328_31_gram395 box30328_31_gram398
private theorem box30328_31_gram394_checked : box30328_31_gram394.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram392_right = true :=
  Tree.checkToFrom_split_eq box30328_31_gram394_run box30328_31_gram394_left_eq box30328_31_gram394_right_eq box30328_31_gram395_checked box30328_31_gram398_checked

def box30328_31_gram392 : Tree 12 := .split 9 0xb052b271a05171a5a372a172327072507150 5 7 (-199853574764677) box30328_31_gram393 box30328_31_gram394
private theorem box30328_31_gram392_checked : box30328_31_gram392.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram391_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram392_run box30328_31_gram392_left_eq box30328_31_gram392_right_eq box30328_31_gram393_checked box30328_31_gram394_checked

private def box30328_31_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram391_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram401_run0 : Option (Grid 12) := box30328_31_gram401_run0Rows.map Grid.ofRows
private theorem box30328_31_gram401_run0_eq : (box30328_31_gram391_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram401_run0 := by decide +kernel

private theorem box30328_31_gram401_run : box30328_31_gram391_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram401_run0 :=
  box30328_31_gram401_run0_eq

def box30328_31_gram401 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram401_checked : box30328_31_gram401.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram391_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram401_run (by decide +kernel)

def box30328_31_gram391 : Tree 12 := .split 1 0x2150 0 7 (108857933793623) box30328_31_gram392 box30328_31_gram401
private theorem box30328_31_gram391_checked : box30328_31_gram391.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram390_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram391_run box30328_31_gram391_left_eq box30328_31_gram391_right_eq box30328_31_gram392_checked box30328_31_gram401_checked

private def box30328_31_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_31_gram390_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_31_gram402_run0 : Option (Grid 12) := box30328_31_gram402_run0Rows.map Grid.ofRows
private theorem box30328_31_gram402_run0_eq : (box30328_31_gram390_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_31_gram402_run0 := by decide +kernel

private theorem box30328_31_gram402_run : box30328_31_gram390_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_31_gram402_run0 :=
  box30328_31_gram402_run0_eq

def box30328_31_gram402 : Tree 12 := .close 1 0x7150
private theorem box30328_31_gram402_checked : box30328_31_gram402.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram390_right = true :=
  Tree.checkToFrom_close_eq box30328_31_gram402_run (by decide +kernel)

def box30328_31_gram390 : Tree 12 := .split 3 0x637232707250 0 5 (131267027983804) box30328_31_gram391 box30328_31_gram402
theorem box30328_31_gram390_checked : box30328_31_gram390.checkToFrom row30328Orientation.signs (fun _ => false) box30328_31_gram389_left = true :=
  Tree.checkToFrom_split_eq box30328_31_gram390_run box30328_31_gram390_left_eq box30328_31_gram390_right_eq box30328_31_gram391_checked box30328_31_gram402_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
