module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part60.Row17549Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17549 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17549_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17549Pattern row17549Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box17549_0_start : Option (Grid 12) := box17549_0_startRows.map Grid.ofRows
private theorem box17549_0_start_eq : (some (angleStart row17549Pattern row17549Cuts (203787883138514, 204157319045446))) = box17549_0_start := by decide +kernel

private def box17549_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_start.bind (run row17549Orientation.signs 10 0x21303210509770952130321097a5403121303210))).map Grid.toRows)
private def box17549_0_gram0_run0 : Option (Grid 12) := box17549_0_gram0_run0Rows.map Grid.ofRows
private theorem box17549_0_gram0_run0_eq : (box17549_0_start.bind (run row17549Orientation.signs 10 0x21303210509770952130321097a5403121303210)) = box17549_0_gram0_run0 := by decide +kernel

private theorem box17549_0_gram0_run : box17549_0_start.bind (run row17549Orientation.signs 10 0x21303210509770952130321097a5403121303210) = box17549_0_gram0_run0 :=
  box17549_0_gram0_run0_eq

private def box17549_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram0_run0 0 0 1 5 (111320701832466) false).map Grid.toRows)
private def box17549_0_gram0_left : Option (Grid 12) := box17549_0_gram0_leftRows.map Grid.ofRows
private theorem box17549_0_gram0_left_eq : splitChild? row17549Orientation.signs box17549_0_gram0_run0 0 0 1 5 (111320701832466) false = box17549_0_gram0_left := by decide +kernel

private def box17549_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram0_run0 0 0 1 5 (111320701832466) true).map Grid.toRows)
private def box17549_0_gram0_right : Option (Grid 12) := box17549_0_gram0_rightRows.map Grid.ofRows
private theorem box17549_0_gram0_right_eq : splitChild? row17549Orientation.signs box17549_0_gram0_run0 0 0 1 5 (111320701832466) true = box17549_0_gram0_right := by decide +kernel

private def box17549_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram0_left.bind (run row17549Orientation.signs 32 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b26452615250414031432132407130213040514031432132402130509773957095426564b26452534150414031432153903240213040314321324021304031432132402130426564b26452403143213240426564b26452403143103210426564b24051))).map Grid.toRows)
private def box17549_0_gram1_run0 : Option (Grid 12) := box17549_0_gram1_run0Rows.map Grid.ofRows
private theorem box17549_0_gram1_run0_eq : (box17549_0_gram0_left.bind (run row17549Orientation.signs 32 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b26452615250414031432132407130213040514031432132402130509773957095426564b26452534150414031432153903240213040314321324021304031432132402130426564b26452403143213240426564b26452403143103210426564b24051)) = box17549_0_gram1_run0 := by decide +kernel

private def box17549_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram1_run0.bind (run row17549Orientation.signs 32 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b264526152504140314321324071302130405140314321324021305097739570954265))).map Grid.toRows)
private def box17549_0_gram1_run32 : Option (Grid 12) := box17549_0_gram1_run32Rows.map Grid.ofRows
private theorem box17549_0_gram1_run32_eq : (box17549_0_gram1_run0.bind (run row17549Orientation.signs 32 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b264526152504140314321324071302130405140314321324021305097739570954265)) = box17549_0_gram1_run32 := by decide +kernel

private def box17549_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram1_run32.bind (run row17549Orientation.signs 29 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b342))).map Grid.toRows)
private def box17549_0_gram1_run64 : Option (Grid 12) := box17549_0_gram1_run64Rows.map Grid.ofRows
private theorem box17549_0_gram1_run64_eq : (box17549_0_gram1_run32.bind (run row17549Orientation.signs 29 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b342)) = box17549_0_gram1_run64 := by decide +kernel

private theorem box17549_0_gram1_run : box17549_0_gram0_left.bind (run row17549Orientation.signs 93 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b26452615250414031432132407130213040514031432132402130509773957095426564b26452534150414031432153903240213040314321324021304031432132402130426564b26452403143213240426564b26452403143103210426564b24051) = box17549_0_gram1_run64 :=
  run_from_eq row17549Orientation.signs 32 61 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b26452615250414031432132407130213040514031432132402130509773957095426564b26452534150414031432153903240213040314321324021304031432132402130426564b26452403143213240426564b26452403143103210426564b24051 box17549_0_gram1_run0_eq (run_from_eq row17549Orientation.signs 32 29 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b264526152504140314321324071302130405140314321324021305097739570954265 box17549_0_gram1_run32_eq (box17549_0_gram1_run64_eq))

private def box17549_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram1_run64 0 0 1 2 (65465843138936) false).map Grid.toRows)
private def box17549_0_gram1_left : Option (Grid 12) := box17549_0_gram1_leftRows.map Grid.ofRows
private theorem box17549_0_gram1_left_eq : splitChild? row17549Orientation.signs box17549_0_gram1_run64 0 0 1 2 (65465843138936) false = box17549_0_gram1_left := by decide +kernel

private def box17549_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram1_run64 0 0 1 2 (65465843138936) true).map Grid.toRows)
private def box17549_0_gram1_right : Option (Grid 12) := box17549_0_gram1_rightRows.map Grid.ofRows
private theorem box17549_0_gram1_right_eq : splitChild? row17549Orientation.signs box17549_0_gram1_run64 0 0 1 2 (65465843138936) true = box17549_0_gram1_right := by decide +kernel

private def box17549_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram1_left.bind (run row17549Orientation.signs 14 0x71a571957185a17591755193713285b15341b5218521432132407130))).map Grid.toRows)
private def box17549_0_gram2_run0 : Option (Grid 12) := box17549_0_gram2_run0Rows.map Grid.ofRows
private theorem box17549_0_gram2_run0_eq : (box17549_0_gram1_left.bind (run row17549Orientation.signs 14 0x71a571957185a17591755193713285b15341b5218521432132407130)) = box17549_0_gram2_run0 := by decide +kernel

private theorem box17549_0_gram2_run : box17549_0_gram1_left.bind (run row17549Orientation.signs 14 0x71a571957185a17591755193713285b15341b5218521432132407130) = box17549_0_gram2_run0 :=
  box17549_0_gram2_run0_eq

def box17549_0_gram2 : Tree 12 := .close 14 0x71a571957185a17591755193713285b15341b5218521432132407130
private theorem box17549_0_gram2_checked : box17549_0_gram2.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box17549_0_gram2_run (by decide +kernel)

private def box17549_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram1_right.bind (run row17549Orientation.signs 14 0x7195978571859853713285b18571b521852153212130712051203210))).map Grid.toRows)
private def box17549_0_gram3_run0 : Option (Grid 12) := box17549_0_gram3_run0Rows.map Grid.ofRows
private theorem box17549_0_gram3_run0_eq : (box17549_0_gram1_right.bind (run row17549Orientation.signs 14 0x7195978571859853713285b18571b521852153212130712051203210)) = box17549_0_gram3_run0 := by decide +kernel

private theorem box17549_0_gram3_run : box17549_0_gram1_right.bind (run row17549Orientation.signs 14 0x7195978571859853713285b18571b521852153212130712051203210) = box17549_0_gram3_run0 :=
  box17549_0_gram3_run0_eq

def box17549_0_gram3 : Tree 12 := .close 14 0x7195978571859853713285b18571b521852153212130712051203210
private theorem box17549_0_gram3_checked : box17549_0_gram3.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box17549_0_gram3_run (by decide +kernel)

def box17549_0_gram1 : Tree 12 := .split 93 0x73b8b79573957095b342b2614051534150414031b52143215390b960324021305097709542655193b083854364b28072b062645261526052b34282b1b26140515341504140314321539032402130509770959175426564b26452615250414031432132407130213040514031432132402130509773957095426564b26452534150414031432153903240213040314321324021304031432132402130426564b26452403143213240426564b26452403143103210426564b24051 1 2 (65465843138936) box17549_0_gram2 box17549_0_gram3
private theorem box17549_0_gram1_checked : box17549_0_gram1.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box17549_0_gram1_run box17549_0_gram1_left_eq box17549_0_gram1_right_eq box17549_0_gram2_checked box17549_0_gram3_checked

private def box17549_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram0_right.bind (run row17549Orientation.signs 29 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2))).map Grid.toRows)
private def box17549_0_gram4_run0 : Option (Grid 12) := box17549_0_gram4_run0Rows.map Grid.ofRows
private theorem box17549_0_gram4_run0_eq : (box17549_0_gram0_right.bind (run row17549Orientation.signs 29 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2)) = box17549_0_gram4_run0 := by decide +kernel

private theorem box17549_0_gram4_run : box17549_0_gram0_right.bind (run row17549Orientation.signs 29 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2) = box17549_0_gram4_run0 :=
  box17549_0_gram4_run0_eq

private def box17549_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram4_run0 0 0 1 2 (81041265027343) false).map Grid.toRows)
private def box17549_0_gram4_left : Option (Grid 12) := box17549_0_gram4_leftRows.map Grid.ofRows
private theorem box17549_0_gram4_left_eq : splitChild? row17549Orientation.signs box17549_0_gram4_run0 0 0 1 2 (81041265027343) false = box17549_0_gram4_left := by decide +kernel

private def box17549_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram4_run0 0 0 1 2 (81041265027343) true).map Grid.toRows)
private def box17549_0_gram4_right : Option (Grid 12) := box17549_0_gram4_rightRows.map Grid.ofRows
private theorem box17549_0_gram4_right_eq : splitChild? row17549Orientation.signs box17549_0_gram4_run0 0 0 1 2 (81041265027343) true = box17549_0_gram4_right := by decide +kernel

private def box17549_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram4_left.bind (run row17549Orientation.signs 27 0x73b8b7957183b960324073b8b795b083b34240314321b9603240b042403143213240b0838072b34282b1403143213240403143213210))).map Grid.toRows)
private def box17549_0_gram5_run0 : Option (Grid 12) := box17549_0_gram5_run0Rows.map Grid.ofRows
private theorem box17549_0_gram5_run0_eq : (box17549_0_gram4_left.bind (run row17549Orientation.signs 27 0x73b8b7957183b960324073b8b795b083b34240314321b9603240b042403143213240b0838072b34282b1403143213240403143213210)) = box17549_0_gram5_run0 := by decide +kernel

private theorem box17549_0_gram5_run : box17549_0_gram4_left.bind (run row17549Orientation.signs 27 0x73b8b7957183b960324073b8b795b083b34240314321b9603240b042403143213240b0838072b34282b1403143213240403143213210) = box17549_0_gram5_run0 :=
  box17549_0_gram5_run0_eq

private def box17549_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram5_run0 0 0 1 5 (157739010438956) false).map Grid.toRows)
private def box17549_0_gram5_left : Option (Grid 12) := box17549_0_gram5_leftRows.map Grid.ofRows
private theorem box17549_0_gram5_left_eq : splitChild? row17549Orientation.signs box17549_0_gram5_run0 0 0 1 5 (157739010438956) false = box17549_0_gram5_left := by decide +kernel

private def box17549_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17549Orientation.signs box17549_0_gram5_run0 0 0 1 5 (157739010438956) true).map Grid.toRows)
private def box17549_0_gram5_right : Option (Grid 12) := box17549_0_gram5_rightRows.map Grid.ofRows
private theorem box17549_0_gram5_right_eq : splitChild? row17549Orientation.signs box17549_0_gram5_run0 0 0 1 5 (157739010438956) true = box17549_0_gram5_right := by decide +kernel

private def box17549_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram5_left.bind (run row17549Orientation.signs 5 0x43203287739553415321))).map Grid.toRows)
private def box17549_0_gram6_run0 : Option (Grid 12) := box17549_0_gram6_run0Rows.map Grid.ofRows
private theorem box17549_0_gram6_run0_eq : (box17549_0_gram5_left.bind (run row17549Orientation.signs 5 0x43203287739553415321)) = box17549_0_gram6_run0 := by decide +kernel

private theorem box17549_0_gram6_run : box17549_0_gram5_left.bind (run row17549Orientation.signs 5 0x43203287739553415321) = box17549_0_gram6_run0 :=
  box17549_0_gram6_run0_eq

def box17549_0_gram6 : Tree 12 := .close 5 0x43203287739553415321
private theorem box17549_0_gram6_checked : box17549_0_gram6.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram5_left = true :=
  Tree.checkToFrom_close_eq box17549_0_gram6_run (by decide +kernel)

private def box17549_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram5_right.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342b781534140314321b960324073b8b795a37571a4b083a143b3427432713240314321b960324073b8a395a375b083b342b142a341534140315321432140212154))).map Grid.toRows)
private def box17549_0_gram7_run0 : Option (Grid 12) := box17549_0_gram7_run0Rows.map Grid.ofRows
private theorem box17549_0_gram7_run0_eq : (box17549_0_gram5_right.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342b781534140314321b960324073b8b795a37571a4b083a143b3427432713240314321b960324073b8a395a375b083b342b142a341534140315321432140212154)) = box17549_0_gram7_run0 := by decide +kernel

private def box17549_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram7_run0.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342))).map Grid.toRows)
private def box17549_0_gram7_run32 : Option (Grid 12) := box17549_0_gram7_run32Rows.map Grid.ofRows
private theorem box17549_0_gram7_run32_eq : (box17549_0_gram7_run0.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342)) = box17549_0_gram7_run32 := by decide +kernel

private def box17549_0_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram7_run32.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397))).map Grid.toRows)
private def box17549_0_gram7_run64 : Option (Grid 12) := box17549_0_gram7_run64Rows.map Grid.ofRows
private theorem box17549_0_gram7_run64_eq : (box17549_0_gram7_run32.bind (run row17549Orientation.signs 32 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397)) = box17549_0_gram7_run64 := by decide +kernel

private def box17549_0_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram7_run64.bind (run row17549Orientation.signs 29 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253))).map Grid.toRows)
private def box17549_0_gram7_run96 : Option (Grid 12) := box17549_0_gram7_run96Rows.map Grid.ofRows
private theorem box17549_0_gram7_run96_eq : (box17549_0_gram7_run64.bind (run row17549Orientation.signs 29 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253)) = box17549_0_gram7_run96 := by decide +kernel

private theorem box17549_0_gram7_run : box17549_0_gram5_right.bind (run row17549Orientation.signs 125 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342b781534140314321b960324073b8b795a37571a4b083a143b3427432713240314321b960324073b8a395a375b083b342b142a341534140315321432140212154) = box17549_0_gram7_run96 :=
  run_from_eq row17549Orientation.signs 32 93 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342b781534140314321b960324073b8b795a37571a4b083a143b3427432713240314321b960324073b8a395a375b083b342b142a341534140315321432140212154 box17549_0_gram7_run0_eq (run_from_eq row17549Orientation.signs 32 61 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342 box17549_0_gram7_run32_eq (run_from_eq row17549Orientation.signs 32 29 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397 box17549_0_gram7_run64_eq (box17549_0_gram7_run96_eq)))

def box17549_0_gram7 : Tree 12 := .close 125 0xb970b96070b990b7b097975370b27082b0727032b781b97182715341b7214321b960324073b891b75397b7957395709571a42154b08397534253a14371b2b342b1427432b7815341403143215021324073b8b597b7957395a37571a4215497534253a143b3427432b781534140314321b960324073b8b5975397b7957395a37571a4b0839753a1437432b78153a973b8b597b795a37571a4a143b3427432b78140314321b960324073b8b597b795a395a37571a4b083a143b342b781534140314321b960324073b8b795a37571a4b083a143b3427432713240314321b960324073b8a395a375b083b342b142a341534140315321432140212154
private theorem box17549_0_gram7_checked : box17549_0_gram7.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box17549_0_gram7_run (by decide +kernel)

def box17549_0_gram5 : Tree 12 := .split 27 0x73b8b7957183b960324073b8b795b083b34240314321b9603240b042403143213240b0838072b34282b1403143213240403143213210 1 5 (157739010438956) box17549_0_gram6 box17549_0_gram7
private theorem box17549_0_gram5_checked : box17549_0_gram5.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box17549_0_gram5_run box17549_0_gram5_left_eq box17549_0_gram5_right_eq box17549_0_gram6_checked box17549_0_gram7_checked

private def box17549_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17549_0_gram4_right.bind (run row17549Orientation.signs 11 0xb18282b1b281823121303210813282b1823121303210))).map Grid.toRows)
private def box17549_0_gram8_run0 : Option (Grid 12) := box17549_0_gram8_run0Rows.map Grid.ofRows
private theorem box17549_0_gram8_run0_eq : (box17549_0_gram4_right.bind (run row17549Orientation.signs 11 0xb18282b1b281823121303210813282b1823121303210)) = box17549_0_gram8_run0 := by decide +kernel

private theorem box17549_0_gram8_run : box17549_0_gram4_right.bind (run row17549Orientation.signs 11 0xb18282b1b281823121303210813282b1823121303210) = box17549_0_gram8_run0 :=
  box17549_0_gram8_run0_eq

def box17549_0_gram8 : Tree 12 := .close 11 0xb18282b1b281823121303210813282b1823121303210
private theorem box17549_0_gram8_checked : box17549_0_gram8.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box17549_0_gram8_run (by decide +kernel)

def box17549_0_gram4 : Tree 12 := .split 29 0x4265b56464b2645242656452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b26452426564b2 1 2 (81041265027343) box17549_0_gram5 box17549_0_gram8
private theorem box17549_0_gram4_checked : box17549_0_gram4.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box17549_0_gram4_run box17549_0_gram4_left_eq box17549_0_gram4_right_eq box17549_0_gram5_checked box17549_0_gram8_checked

def box17549_0_gram0 : Tree 12 := .split 10 0x21303210509770952130321097a5403121303210 1 5 (111320701832466) box17549_0_gram1 box17549_0_gram4
private theorem box17549_0_gram0_checked : box17549_0_gram0.checkToFrom row17549Orientation.signs (fun _ => false) box17549_0_start = true :=
  Tree.checkToFrom_split_eq box17549_0_gram0_run box17549_0_gram0_left_eq box17549_0_gram0_right_eq box17549_0_gram1_checked box17549_0_gram4_checked

def box17549_0 : CoherenceTree 12 := .box box17549_0_gram0

theorem box17549_0_checked : box17549_0.withAngles row17549Pattern row17549Orientation.signs row17549Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17549Pattern) (s := row17549Orientation.signs) (cuts := row17549Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box17549_0_gram0)
    box17549_0_start_eq box17549_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
