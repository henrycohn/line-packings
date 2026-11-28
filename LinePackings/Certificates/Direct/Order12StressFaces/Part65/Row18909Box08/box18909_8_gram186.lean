module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box18909_8_gram186_run : box18909_8_gram154_right.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram154_right :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram154_right

private def box18909_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram154_right 0 0 5 9 (95748910484305) false).map Grid.toRows)
private def box18909_8_gram186_left : Option (Grid 12) := box18909_8_gram186_leftRows.map Grid.ofRows
private theorem box18909_8_gram186_left_eq : splitChild? row18909Orientation.signs box18909_8_gram154_right 0 0 5 9 (95748910484305) false = box18909_8_gram186_left := by decide +kernel

private def box18909_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram154_right 0 0 5 9 (95748910484305) true).map Grid.toRows)
private def box18909_8_gram186_right : Option (Grid 12) := box18909_8_gram186_rightRows.map Grid.ofRows
private theorem box18909_8_gram186_right_eq : splitChild? row18909Orientation.signs box18909_8_gram154_right 0 0 5 9 (95748910484305) true = box18909_8_gram186_right := by decide +kernel

private theorem box18909_8_gram187_run : box18909_8_gram186_left.bind (run row18909Orientation.signs 0 0x0) = box18909_8_gram186_left :=
  run_from_zero row18909Orientation.signs 0 box18909_8_gram186_left

private def box18909_8_gram187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram186_left 0 0 1 9 (52557062044436) false).map Grid.toRows)
private def box18909_8_gram187_left : Option (Grid 12) := box18909_8_gram187_leftRows.map Grid.ofRows
private theorem box18909_8_gram187_left_eq : splitChild? row18909Orientation.signs box18909_8_gram186_left 0 0 1 9 (52557062044436) false = box18909_8_gram187_left := by decide +kernel

private def box18909_8_gram187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram186_left 0 0 1 9 (52557062044436) true).map Grid.toRows)
private def box18909_8_gram187_right : Option (Grid 12) := box18909_8_gram187_rightRows.map Grid.ofRows
private theorem box18909_8_gram187_right_eq : splitChild? row18909Orientation.signs box18909_8_gram186_left 0 0 1 9 (52557062044436) true = box18909_8_gram187_right := by decide +kernel

private def box18909_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram187_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615232919251923121306320321021936592329192519231))).map Grid.toRows)
private def box18909_8_gram188_run0 : Option (Grid 12) := box18909_8_gram188_run0Rows.map Grid.ofRows
private theorem box18909_8_gram188_run0_eq : (box18909_8_gram187_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615232919251923121306320321021936592329192519231)) = box18909_8_gram188_run0 := by decide +kernel

private theorem box18909_8_gram188_run : box18909_8_gram187_left.bind (run row18909Orientation.signs 17 0x61946493639261929152615232919251923121306320321021936592329192519231) = box18909_8_gram188_run0 :=
  box18909_8_gram188_run0_eq

def box18909_8_gram188 : Tree 12 := .close 17 0x61946493639261929152615232919251923121306320321021936592329192519231
private theorem box18909_8_gram188_checked : box18909_8_gram188.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram187_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram188_run (by decide +kernel)

private def box18909_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram187_right.bind (run row18909Orientation.signs 2 0x54919051))).map Grid.toRows)
private def box18909_8_gram189_run0 : Option (Grid 12) := box18909_8_gram189_run0Rows.map Grid.ofRows
private theorem box18909_8_gram189_run0_eq : (box18909_8_gram187_right.bind (run row18909Orientation.signs 2 0x54919051)) = box18909_8_gram189_run0 := by decide +kernel

private theorem box18909_8_gram189_run : box18909_8_gram187_right.bind (run row18909Orientation.signs 2 0x54919051) = box18909_8_gram189_run0 :=
  box18909_8_gram189_run0_eq

private def box18909_8_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram189_run0 0 0 3 9 (-45341255885944) false).map Grid.toRows)
private def box18909_8_gram189_left : Option (Grid 12) := box18909_8_gram189_leftRows.map Grid.ofRows
private theorem box18909_8_gram189_left_eq : splitChild? row18909Orientation.signs box18909_8_gram189_run0 0 0 3 9 (-45341255885944) false = box18909_8_gram189_left := by decide +kernel

private def box18909_8_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram189_run0 0 0 3 9 (-45341255885944) true).map Grid.toRows)
private def box18909_8_gram189_right : Option (Grid 12) := box18909_8_gram189_rightRows.map Grid.ofRows
private theorem box18909_8_gram189_right_eq : splitChild? row18909Orientation.signs box18909_8_gram189_run0 0 0 3 9 (-45341255885944) true = box18909_8_gram189_right := by decide +kernel

private def box18909_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram189_left.bind (run row18909Orientation.signs 2 0x90316390))).map Grid.toRows)
private def box18909_8_gram190_run0 : Option (Grid 12) := box18909_8_gram190_run0Rows.map Grid.ofRows
private theorem box18909_8_gram190_run0_eq : (box18909_8_gram189_left.bind (run row18909Orientation.signs 2 0x90316390)) = box18909_8_gram190_run0 := by decide +kernel

private theorem box18909_8_gram190_run : box18909_8_gram189_left.bind (run row18909Orientation.signs 2 0x90316390) = box18909_8_gram190_run0 :=
  box18909_8_gram190_run0_eq

private def box18909_8_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram190_run0 0 0 5 9 (78441528684424) false).map Grid.toRows)
private def box18909_8_gram190_left : Option (Grid 12) := box18909_8_gram190_leftRows.map Grid.ofRows
private theorem box18909_8_gram190_left_eq : splitChild? row18909Orientation.signs box18909_8_gram190_run0 0 0 5 9 (78441528684424) false = box18909_8_gram190_left := by decide +kernel

private def box18909_8_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_8_gram190_run0 0 0 5 9 (78441528684424) true).map Grid.toRows)
private def box18909_8_gram190_right : Option (Grid 12) := box18909_8_gram190_rightRows.map Grid.ofRows
private theorem box18909_8_gram190_right_eq : splitChild? row18909Orientation.signs box18909_8_gram190_run0 0 0 5 9 (78441528684424) true = box18909_8_gram190_right := by decide +kernel

private def box18909_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram190_left.bind (run row18909Orientation.signs 32 0x91629261925121303210219661956194649392536392615265322130321021966152653263912130321061946593649321536392639092536092905150212130321092532153439121303210439521535391))).map Grid.toRows)
private def box18909_8_gram191_run0 : Option (Grid 12) := box18909_8_gram191_run0Rows.map Grid.ofRows
private theorem box18909_8_gram191_run0_eq : (box18909_8_gram190_left.bind (run row18909Orientation.signs 32 0x91629261925121303210219661956194649392536392615265322130321021966152653263912130321061946593649321536392639092536092905150212130321092532153439121303210439521535391)) = box18909_8_gram191_run0 := by decide +kernel

private def box18909_8_gram191_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram191_run0.bind (run row18909Orientation.signs 9 0x916292619251213032102196619561946493))).map Grid.toRows)
private def box18909_8_gram191_run32 : Option (Grid 12) := box18909_8_gram191_run32Rows.map Grid.ofRows
private theorem box18909_8_gram191_run32_eq : (box18909_8_gram191_run0.bind (run row18909Orientation.signs 9 0x916292619251213032102196619561946493)) = box18909_8_gram191_run32 := by decide +kernel

private theorem box18909_8_gram191_run : box18909_8_gram190_left.bind (run row18909Orientation.signs 41 0x91629261925121303210219661956194649392536392615265322130321021966152653263912130321061946593649321536392639092536092905150212130321092532153439121303210439521535391) = box18909_8_gram191_run32 :=
  run_from_eq row18909Orientation.signs 32 9 0x91629261925121303210219661956194649392536392615265322130321021966152653263912130321061946593649321536392639092536092905150212130321092532153439121303210439521535391 box18909_8_gram191_run0_eq (box18909_8_gram191_run32_eq)

def box18909_8_gram191 : Tree 12 := .close 41 0x91629261925121303210219661956194649392536392615265322130321021966152653263912130321061946593649321536392639092536092905150212130321092532153439121303210439521535391
private theorem box18909_8_gram191_checked : box18909_8_gram191.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram190_left = true :=
  Tree.checkToFrom_close_eq box18909_8_gram191_run (by decide +kernel)

private def box18909_8_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram190_right.bind (run row18909Orientation.signs 32 0x312021966194645392536392615265326391432121303210429621966194649363926152653263913210619464932193925363924231639021303210925321536052439190515021213032104395659321535391))).map Grid.toRows)
private def box18909_8_gram192_run0 : Option (Grid 12) := box18909_8_gram192_run0Rows.map Grid.ofRows
private theorem box18909_8_gram192_run0_eq : (box18909_8_gram190_right.bind (run row18909Orientation.signs 32 0x312021966194645392536392615265326391432121303210429621966194649363926152653263913210619464932193925363924231639021303210925321536052439190515021213032104395659321535391)) = box18909_8_gram192_run0 := by decide +kernel

private def box18909_8_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram192_run0.bind (run row18909Orientation.signs 10 0x3120219661946453925363926152653263914321))).map Grid.toRows)
private def box18909_8_gram192_run32 : Option (Grid 12) := box18909_8_gram192_run32Rows.map Grid.ofRows
private theorem box18909_8_gram192_run32_eq : (box18909_8_gram192_run0.bind (run row18909Orientation.signs 10 0x3120219661946453925363926152653263914321)) = box18909_8_gram192_run32 := by decide +kernel

private theorem box18909_8_gram192_run : box18909_8_gram190_right.bind (run row18909Orientation.signs 42 0x312021966194645392536392615265326391432121303210429621966194649363926152653263913210619464932193925363924231639021303210925321536052439190515021213032104395659321535391) = box18909_8_gram192_run32 :=
  run_from_eq row18909Orientation.signs 32 10 0x312021966194645392536392615265326391432121303210429621966194649363926152653263913210619464932193925363924231639021303210925321536052439190515021213032104395659321535391 box18909_8_gram192_run0_eq (box18909_8_gram192_run32_eq)

def box18909_8_gram192 : Tree 12 := .close 42 0x312021966194645392536392615265326391432121303210429621966194649363926152653263913210619464932193925363924231639021303210925321536052439190515021213032104395659321535391
private theorem box18909_8_gram192_checked : box18909_8_gram192.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram190_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram192_run (by decide +kernel)

def box18909_8_gram190 : Tree 12 := .split 2 0x90316390 5 9 (78441528684424) box18909_8_gram191 box18909_8_gram192
private theorem box18909_8_gram190_checked : box18909_8_gram190.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram189_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram190_run box18909_8_gram190_left_eq box18909_8_gram190_right_eq box18909_8_gram191_checked box18909_8_gram192_checked

private def box18909_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram189_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392535391))).map Grid.toRows)
private def box18909_8_gram193_run0 : Option (Grid 12) := box18909_8_gram193_run0Rows.map Grid.ofRows
private theorem box18909_8_gram193_run0_eq : (box18909_8_gram189_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392535391)) = box18909_8_gram193_run0 := by decide +kernel

private theorem box18909_8_gram193_run : box18909_8_gram189_right.bind (run row18909Orientation.signs 13 0x4321429664936392439192316390213032104395219392535391) = box18909_8_gram193_run0 :=
  box18909_8_gram193_run0_eq

def box18909_8_gram193 : Tree 12 := .close 13 0x4321429664936392439192316390213032104395219392535391
private theorem box18909_8_gram193_checked : box18909_8_gram193.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram189_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram193_run (by decide +kernel)

def box18909_8_gram189 : Tree 12 := .split 2 0x54919051 3 9 (-45341255885944) box18909_8_gram190 box18909_8_gram193
private theorem box18909_8_gram189_checked : box18909_8_gram189.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram187_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram189_run box18909_8_gram189_left_eq box18909_8_gram189_right_eq box18909_8_gram190_checked box18909_8_gram193_checked

def box18909_8_gram187 : Tree 12 := .split 0 0x0 1 9 (52557062044436) box18909_8_gram188 box18909_8_gram189
private theorem box18909_8_gram187_checked : box18909_8_gram187.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram186_left = true :=
  Tree.checkToFrom_split_eq box18909_8_gram187_run box18909_8_gram187_left_eq box18909_8_gram187_right_eq box18909_8_gram188_checked box18909_8_gram189_checked

private def box18909_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram186_right.bind (run row18909Orientation.signs 32 0x2196619461926472913276917491729192519231423121303210219661946493729363924392619291329251923142319321213061203210429664932193609291326032925192319031932121303210439521936392913254919251923193212130321021939132925193212130321021939132925192319321213032102193769291327291925163902130321060529132925190519231903150212130321021939253213032106593729321939253725391329251905192312130321021939253))).map Grid.toRows)
private def box18909_8_gram194_run0 : Option (Grid 12) := box18909_8_gram194_run0Rows.map Grid.ofRows
private theorem box18909_8_gram194_run0_eq : (box18909_8_gram186_right.bind (run row18909Orientation.signs 32 0x2196619461926472913276917491729192519231423121303210219661946493729363924392619291329251923142319321213061203210429664932193609291326032925192319031932121303210439521936392913254919251923193212130321021939132925193212130321021939132925192319321213032102193769291327291925163902130321060529132925190519231903150212130321021939253213032106593729321939253725391329251905192312130321021939253)) = box18909_8_gram194_run0 := by decide +kernel

private def box18909_8_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram194_run0.bind (run row18909Orientation.signs 32 0x21966194619264729132769174917291925192314231213032102196619464937293639243926192913292519231423193212130612032104296649321936092913260329251923190319321213032104395219363929132549192519231932121303210219391329251932121303210219391329251923193212130321021937692))).map Grid.toRows)
private def box18909_8_gram194_run32 : Option (Grid 12) := box18909_8_gram194_run32Rows.map Grid.ofRows
private theorem box18909_8_gram194_run32_eq : (box18909_8_gram194_run0.bind (run row18909Orientation.signs 32 0x21966194619264729132769174917291925192314231213032102196619464937293639243926192913292519231423193212130612032104296649321936092913260329251923190319321213032104395219363929132549192519231932121303210219391329251932121303210219391329251923193212130321021937692)) = box18909_8_gram194_run32 := by decide +kernel

private def box18909_8_gram194_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram194_run32.bind (run row18909Orientation.signs 32 0x219661946192647291327691749172919251923142312130321021966194649372936392439261929132925192314231932121306120321042966493219360929132))).map Grid.toRows)
private def box18909_8_gram194_run64 : Option (Grid 12) := box18909_8_gram194_run64Rows.map Grid.ofRows
private theorem box18909_8_gram194_run64_eq : (box18909_8_gram194_run32.bind (run row18909Orientation.signs 32 0x219661946192647291327691749172919251923142312130321021966194649372936392439261929132925192314231932121306120321042966493219360929132)) = box18909_8_gram194_run64 := by decide +kernel

private def box18909_8_gram194_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram194_run64.bind (run row18909Orientation.signs 1 0x2196))).map Grid.toRows)
private def box18909_8_gram194_run96 : Option (Grid 12) := box18909_8_gram194_run96Rows.map Grid.ofRows
private theorem box18909_8_gram194_run96_eq : (box18909_8_gram194_run64.bind (run row18909Orientation.signs 1 0x2196)) = box18909_8_gram194_run96 := by decide +kernel

private theorem box18909_8_gram194_run : box18909_8_gram186_right.bind (run row18909Orientation.signs 97 0x2196619461926472913276917491729192519231423121303210219661946493729363924392619291329251923142319321213061203210429664932193609291326032925192319031932121303210439521936392913254919251923193212130321021939132925193212130321021939132925192319321213032102193769291327291925163902130321060529132925190519231903150212130321021939253213032106593729321939253725391329251905192312130321021939253) = box18909_8_gram194_run96 :=
  run_from_eq row18909Orientation.signs 32 65 0x2196619461926472913276917491729192519231423121303210219661946493729363924392619291329251923142319321213061203210429664932193609291326032925192319031932121303210439521936392913254919251923193212130321021939132925193212130321021939132925192319321213032102193769291327291925163902130321060529132925190519231903150212130321021939253213032106593729321939253725391329251905192312130321021939253 box18909_8_gram194_run0_eq (run_from_eq row18909Orientation.signs 32 33 0x21966194619264729132769174917291925192314231213032102196619464937293639243926192913292519231423193212130612032104296649321936092913260329251923190319321213032104395219363929132549192519231932121303210219391329251932121303210219391329251923193212130321021937692 box18909_8_gram194_run32_eq (run_from_eq row18909Orientation.signs 32 1 0x219661946192647291327691749172919251923142312130321021966194649372936392439261929132925192314231932121306120321042966493219360929132 box18909_8_gram194_run64_eq (box18909_8_gram194_run96_eq)))

def box18909_8_gram194 : Tree 12 := .close 97 0x2196619461926472913276917491729192519231423121303210219661946493729363924392619291329251923142319321213061203210429664932193609291326032925192319031932121303210439521936392913254919251923193212130321021939132925193212130321021939132925192319321213032102193769291327291925163902130321060529132925190519231903150212130321021939253213032106593729321939253725391329251905192312130321021939253
private theorem box18909_8_gram194_checked : box18909_8_gram194.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram186_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram194_run (by decide +kernel)

def box18909_8_gram186 : Tree 12 := .split 0 0x0 5 9 (95748910484305) box18909_8_gram187 box18909_8_gram194
theorem box18909_8_gram186_checked : box18909_8_gram186.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram154_right = true :=
  Tree.checkToFrom_split_eq box18909_8_gram186_run box18909_8_gram186_left_eq box18909_8_gram186_right_eq box18909_8_gram187_checked box18909_8_gram194_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
