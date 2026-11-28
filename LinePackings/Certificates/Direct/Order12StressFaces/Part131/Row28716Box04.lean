module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part131.Row28716Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28716 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28716_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28716Pattern row28716Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box28716_4_start : Option (Grid 12) := box28716_4_startRows.map Grid.ofRows
private theorem box28716_4_start_eq : (some (angleStart row28716Pattern row28716Cuts (207851678114774, 208221114021707))) = box28716_4_start := by decide +kernel

private def box28716_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_start.bind (run row28716Orientation.signs 17 0x6491a983a85394a0321085baa8538291219085bab198b1a5b9a391a3a15386719471))).map Grid.toRows)
private def box28716_4_gram0_run0 : Option (Grid 12) := box28716_4_gram0_run0Rows.map Grid.ofRows
private theorem box28716_4_gram0_run0_eq : (box28716_4_start.bind (run row28716Orientation.signs 17 0x6491a983a85394a0321085baa8538291219085bab198b1a5b9a391a3a15386719471)) = box28716_4_gram0_run0 := by decide +kernel

private theorem box28716_4_gram0_run : box28716_4_start.bind (run row28716Orientation.signs 17 0x6491a983a85394a0321085baa8538291219085bab198b1a5b9a391a3a15386719471) = box28716_4_gram0_run0 :=
  box28716_4_gram0_run0_eq

private def box28716_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram0_run0 0 0 4 8 (-101585488122641) false).map Grid.toRows)
private def box28716_4_gram0_left : Option (Grid 12) := box28716_4_gram0_leftRows.map Grid.ofRows
private theorem box28716_4_gram0_left_eq : splitChild? row28716Orientation.signs box28716_4_gram0_run0 0 0 4 8 (-101585488122641) false = box28716_4_gram0_left := by decide +kernel

private def box28716_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram0_run0 0 0 4 8 (-101585488122641) true).map Grid.toRows)
private def box28716_4_gram0_right : Option (Grid 12) := box28716_4_gram0_rightRows.map Grid.ofRows
private theorem box28716_4_gram0_right_eq : splitChild? row28716Orientation.signs box28716_4_gram0_run0 0 0 4 8 (-101585488122641) true = box28716_4_gram0_right := by decide +kernel

private def box28716_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram0_left.bind (run row28716Orientation.signs 19 0x961061a890a68693a1436342614260426491634142314031942143213240428743a554814381))).map Grid.toRows)
private def box28716_4_gram1_run0 : Option (Grid 12) := box28716_4_gram1_run0Rows.map Grid.ofRows
private theorem box28716_4_gram1_run0_eq : (box28716_4_gram0_left.bind (run row28716Orientation.signs 19 0x961061a890a68693a1436342614260426491634142314031942143213240428743a554814381)) = box28716_4_gram1_run0 := by decide +kernel

private theorem box28716_4_gram1_run : box28716_4_gram0_left.bind (run row28716Orientation.signs 19 0x961061a890a68693a1436342614260426491634142314031942143213240428743a554814381) = box28716_4_gram1_run0 :=
  box28716_4_gram1_run0_eq

def box28716_4_gram1 : Tree 12 := .close 19 0x961061a890a68693a1436342614260426491634142314031942143213240428743a554814381
private theorem box28716_4_gram1_checked : box28716_4_gram1.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box28716_4_gram1_run (by decide +kernel)

private def box28716_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram0_right.bind (run row28716Orientation.signs 5 0x43b2b287827171b4b784))).map Grid.toRows)
private def box28716_4_gram2_run0 : Option (Grid 12) := box28716_4_gram2_run0Rows.map Grid.ofRows
private theorem box28716_4_gram2_run0_eq : (box28716_4_gram0_right.bind (run row28716Orientation.signs 5 0x43b2b287827171b4b784)) = box28716_4_gram2_run0 := by decide +kernel

private theorem box28716_4_gram2_run : box28716_4_gram0_right.bind (run row28716Orientation.signs 5 0x43b2b287827171b4b784) = box28716_4_gram2_run0 :=
  box28716_4_gram2_run0_eq

private def box28716_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram2_run0 0 0 3 4 (122629337123121) false).map Grid.toRows)
private def box28716_4_gram2_left : Option (Grid 12) := box28716_4_gram2_leftRows.map Grid.ofRows
private theorem box28716_4_gram2_left_eq : splitChild? row28716Orientation.signs box28716_4_gram2_run0 0 0 3 4 (122629337123121) false = box28716_4_gram2_left := by decide +kernel

private def box28716_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram2_run0 0 0 3 4 (122629337123121) true).map Grid.toRows)
private def box28716_4_gram2_right : Option (Grid 12) := box28716_4_gram2_rightRows.map Grid.ofRows
private theorem box28716_4_gram2_right_eq : splitChild? row28716Orientation.signs box28716_4_gram2_run0 0 0 3 4 (122629337123121) true = box28716_4_gram2_right := by decide +kernel

private def box28716_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram2_left.bind (run row28716Orientation.signs 3 0x94a043a55431))).map Grid.toRows)
private def box28716_4_gram3_run0 : Option (Grid 12) := box28716_4_gram3_run0Rows.map Grid.ofRows
private theorem box28716_4_gram3_run0_eq : (box28716_4_gram2_left.bind (run row28716Orientation.signs 3 0x94a043a55431)) = box28716_4_gram3_run0 := by decide +kernel

private theorem box28716_4_gram3_run : box28716_4_gram2_left.bind (run row28716Orientation.signs 3 0x94a043a55431) = box28716_4_gram3_run0 :=
  box28716_4_gram3_run0_eq

private def box28716_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram3_run0 0 0 4 8 (-63540729263870) false).map Grid.toRows)
private def box28716_4_gram3_left : Option (Grid 12) := box28716_4_gram3_leftRows.map Grid.ofRows
private theorem box28716_4_gram3_left_eq : splitChild? row28716Orientation.signs box28716_4_gram3_run0 0 0 4 8 (-63540729263870) false = box28716_4_gram3_left := by decide +kernel

private def box28716_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram3_run0 0 0 4 8 (-63540729263870) true).map Grid.toRows)
private def box28716_4_gram3_right : Option (Grid 12) := box28716_4_gram3_rightRows.map Grid.ofRows
private theorem box28716_4_gram3_right_eq : splitChild? row28716Orientation.signs box28716_4_gram3_run0 0 0 4 8 (-63540729263870) true = box28716_4_gram3_right := by decide +kernel

private def box28716_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram3_left.bind (run row28716Orientation.signs 1 0x6094))).map Grid.toRows)
private def box28716_4_gram4_run0 : Option (Grid 12) := box28716_4_gram4_run0Rows.map Grid.ofRows
private theorem box28716_4_gram4_run0_eq : (box28716_4_gram3_left.bind (run row28716Orientation.signs 1 0x6094)) = box28716_4_gram4_run0 := by decide +kernel

private theorem box28716_4_gram4_run : box28716_4_gram3_left.bind (run row28716Orientation.signs 1 0x6094) = box28716_4_gram4_run0 :=
  box28716_4_gram4_run0_eq

private def box28716_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram4_run0 0 0 3 4 (91855185128134) false).map Grid.toRows)
private def box28716_4_gram4_left : Option (Grid 12) := box28716_4_gram4_leftRows.map Grid.ofRows
private theorem box28716_4_gram4_left_eq : splitChild? row28716Orientation.signs box28716_4_gram4_run0 0 0 3 4 (91855185128134) false = box28716_4_gram4_left := by decide +kernel

private def box28716_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28716Orientation.signs box28716_4_gram4_run0 0 0 3 4 (91855185128134) true).map Grid.toRows)
private def box28716_4_gram4_right : Option (Grid 12) := box28716_4_gram4_rightRows.map Grid.ofRows
private theorem box28716_4_gram4_right_eq : splitChild? row28716Orientation.signs box28716_4_gram4_run0 0 0 3 4 (91855185128134) true = box28716_4_gram4_right := by decide +kernel

private def box28716_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram4_left.bind (run row28716Orientation.signs 2 0x10a5a143))).map Grid.toRows)
private def box28716_4_gram5_run0 : Option (Grid 12) := box28716_4_gram5_run0Rows.map Grid.ofRows
private theorem box28716_4_gram5_run0_eq : (box28716_4_gram4_left.bind (run row28716Orientation.signs 2 0x10a5a143)) = box28716_4_gram5_run0 := by decide +kernel

private theorem box28716_4_gram5_run : box28716_4_gram4_left.bind (run row28716Orientation.signs 2 0x10a5a143) = box28716_4_gram5_run0 :=
  box28716_4_gram5_run0_eq

def box28716_4_gram5 : Tree 12 := .close 2 0x10a5a143
private theorem box28716_4_gram5_checked : box28716_4_gram5.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box28716_4_gram5_run (by decide +kernel)

private def box28716_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram4_right.bind (run row28716Orientation.signs 32 0x9064649294626042649042909470924064206094907270426042429094709740942064a842877094709286918291942061a82197428771b4869182919481219061a8b1982197b1a5b97494a391a3a1434031))).map Grid.toRows)
private def box28716_4_gram6_run0 : Option (Grid 12) := box28716_4_gram6_run0Rows.map Grid.ofRows
private theorem box28716_4_gram6_run0_eq : (box28716_4_gram4_right.bind (run row28716Orientation.signs 32 0x9064649294626042649042909470924064206094907270426042429094709740942064a842877094709286918291942061a82197428771b4869182919481219061a8b1982197b1a5b97494a391a3a1434031)) = box28716_4_gram6_run0 := by decide +kernel

private def box28716_4_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram6_run0.bind (run row28716Orientation.signs 9 0x906464929462604264904290947092406420))).map Grid.toRows)
private def box28716_4_gram6_run32 : Option (Grid 12) := box28716_4_gram6_run32Rows.map Grid.ofRows
private theorem box28716_4_gram6_run32_eq : (box28716_4_gram6_run0.bind (run row28716Orientation.signs 9 0x906464929462604264904290947092406420)) = box28716_4_gram6_run32 := by decide +kernel

private theorem box28716_4_gram6_run : box28716_4_gram4_right.bind (run row28716Orientation.signs 41 0x9064649294626042649042909470924064206094907270426042429094709740942064a842877094709286918291942061a82197428771b4869182919481219061a8b1982197b1a5b97494a391a3a1434031) = box28716_4_gram6_run32 :=
  run_from_eq row28716Orientation.signs 32 9 0x9064649294626042649042909470924064206094907270426042429094709740942064a842877094709286918291942061a82197428771b4869182919481219061a8b1982197b1a5b97494a391a3a1434031 box28716_4_gram6_run0_eq (box28716_4_gram6_run32_eq)

def box28716_4_gram6 : Tree 12 := .close 41 0x9064649294626042649042909470924064206094907270426042429094709740942064a842877094709286918291942061a82197428771b4869182919481219061a8b1982197b1a5b97494a391a3a1434031
private theorem box28716_4_gram6_checked : box28716_4_gram6.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box28716_4_gram6_run (by decide +kernel)

def box28716_4_gram4 : Tree 12 := .split 1 0x6094 3 4 (91855185128134) box28716_4_gram5 box28716_4_gram6
private theorem box28716_4_gram4_checked : box28716_4_gram4.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box28716_4_gram4_run box28716_4_gram4_left_eq box28716_4_gram4_right_eq box28716_4_gram5_checked box28716_4_gram6_checked

private def box28716_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram3_right.bind (run row28716Orientation.signs 3 0x938484939481))).map Grid.toRows)
private def box28716_4_gram7_run0 : Option (Grid 12) := box28716_4_gram7_run0Rows.map Grid.ofRows
private theorem box28716_4_gram7_run0_eq : (box28716_4_gram3_right.bind (run row28716Orientation.signs 3 0x938484939481)) = box28716_4_gram7_run0 := by decide +kernel

private theorem box28716_4_gram7_run : box28716_4_gram3_right.bind (run row28716Orientation.signs 3 0x938484939481) = box28716_4_gram7_run0 :=
  box28716_4_gram7_run0_eq

def box28716_4_gram7 : Tree 12 := .close 3 0x938484939481
private theorem box28716_4_gram7_checked : box28716_4_gram7.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram3_right = true :=
  Tree.checkToFrom_close_eq box28716_4_gram7_run (by decide +kernel)

def box28716_4_gram3 : Tree 12 := .split 3 0x94a043a55431 4 8 (-63540729263870) box28716_4_gram4 box28716_4_gram7
private theorem box28716_4_gram3_checked : box28716_4_gram3.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box28716_4_gram3_run box28716_4_gram3_left_eq box28716_4_gram3_right_eq box28716_4_gram4_checked box28716_4_gram7_checked

private def box28716_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram2_right.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b19842972197b28771b4b97491a3a15343b28291409182715341423194a0219094303210b1984297219754a391a3a15343b2409194815341423154b394a343b24231))).map Grid.toRows)
private def box28716_4_gram8_run0 : Option (Grid 12) := box28716_4_gram8_run0Rows.map Grid.ofRows
private theorem box28716_4_gram8_run0_eq : (box28716_4_gram2_right.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b19842972197b28771b4b97491a3a15343b28291409182715341423194a0219094303210b1984297219754a391a3a15343b2409194815341423154b394a343b24231)) = box28716_4_gram8_run0 := by decide +kernel

private def box28716_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram8_run0.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b198))).map Grid.toRows)
private def box28716_4_gram8_run32 : Option (Grid 12) := box28716_4_gram8_run32Rows.map Grid.ofRows
private theorem box28716_4_gram8_run32_eq : (box28716_4_gram8_run0.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b198)) = box28716_4_gram8_run32 := by decide +kernel

private def box28716_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram8_run32.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b4))).map Grid.toRows)
private def box28716_4_gram8_run64 : Option (Grid 12) := box28716_4_gram8_run64Rows.map Grid.ofRows
private theorem box28716_4_gram8_run64_eq : (box28716_4_gram8_run32.bind (run row28716Orientation.signs 32 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b4)) = box28716_4_gram8_run64 := by decide +kernel

private def box28716_4_gram8_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28716_4_gram8_run64.bind (run row28716Orientation.signs 24 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a23142319721))).map Grid.toRows)
private def box28716_4_gram8_run96 : Option (Grid 12) := box28716_4_gram8_run96Rows.map Grid.ofRows
private theorem box28716_4_gram8_run96_eq : (box28716_4_gram8_run64.bind (run row28716Orientation.signs 24 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a23142319721)) = box28716_4_gram8_run96 := by decide +kernel

private theorem box28716_4_gram8_run : box28716_4_gram2_right.bind (run row28716Orientation.signs 120 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b19842972197b28771b4b97491a3a15343b28291409182715341423194a0219094303210b1984297219754a391a3a15343b2409194815341423154b394a343b24231) = box28716_4_gram8_run96 :=
  run_from_eq row28716Orientation.signs 32 88 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b19842972197b28771b4b97491a3a15343b28291409182715341423194a0219094303210b1984297219754a391a3a15343b2409194815341423154b394a343b24231 box28716_4_gram8_run0_eq (run_from_eq row28716Orientation.signs 32 56 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b198 box28716_4_gram8_run32_eq (run_from_eq row28716Orientation.signs 32 24 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b4 box28716_4_gram8_run64_eq (box28716_4_gram8_run96_eq)))

def box28716_4_gram8 : Tree 12 := .close 120 0x90727042409197814231219094204297219792a6a29671b491a381a3a14343b271927092947240919271a2314231972194a02190a9403210b1982197b28771b491a381a3a853b243a14343b29472b93282914091927182714231a031972194a02190321085bab19842972197b28771b491a3a853a14343b29472b932829140919271827153414231972121903210b1982197b28771b4b97491a3b243a14343b282918271423194a0219094303210b19842972197b28771b4b97491a3a15343b28291409182715341423194a0219094303210b1984297219754a391a3a15343b2409194815341423154b394a343b24231
private theorem box28716_4_gram8_checked : box28716_4_gram8.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box28716_4_gram8_run (by decide +kernel)

def box28716_4_gram2 : Tree 12 := .split 5 0x43b2b287827171b4b784 3 4 (122629337123121) box28716_4_gram3 box28716_4_gram8
private theorem box28716_4_gram2_checked : box28716_4_gram2.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box28716_4_gram2_run box28716_4_gram2_left_eq box28716_4_gram2_right_eq box28716_4_gram3_checked box28716_4_gram8_checked

def box28716_4_gram0 : Tree 12 := .split 17 0x6491a983a85394a0321085baa8538291219085bab198b1a5b9a391a3a15386719471 4 8 (-101585488122641) box28716_4_gram1 box28716_4_gram2
private theorem box28716_4_gram0_checked : box28716_4_gram0.checkToFrom row28716Orientation.signs (fun _ => false) box28716_4_start = true :=
  Tree.checkToFrom_split_eq box28716_4_gram0_run box28716_4_gram0_left_eq box28716_4_gram0_right_eq box28716_4_gram1_checked box28716_4_gram2_checked

def box28716_4 : CoherenceTree 12 := .box box28716_4_gram0

theorem box28716_4_checked : box28716_4.withAngles row28716Pattern row28716Orientation.signs row28716Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28716Pattern) (s := row28716Orientation.signs) (cuts := row28716Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box28716_4_gram0)
    box28716_4_start_eq box28716_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
