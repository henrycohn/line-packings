module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part136.Row30243Box12.Bounds

/-! # Gram checks for row 30243 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30243_12_gram1_run : box30243_12_gram0_left.bind (run row30243Orientation.signs 0 0x0) = box30243_12_gram0_left :=
  run_from_zero row30243Orientation.signs 0 box30243_12_gram0_left

private def box30243_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram0_left 0 0 3 4 (-791826108512) false).map Grid.toRows)
private def box30243_12_gram1_left : Option (Grid 12) := box30243_12_gram1_leftRows.map Grid.ofRows
private theorem box30243_12_gram1_left_eq : splitChild? row30243Orientation.signs box30243_12_gram0_left 0 0 3 4 (-791826108512) false = box30243_12_gram1_left := by decide +kernel

private def box30243_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram0_left 0 0 3 4 (-791826108512) true).map Grid.toRows)
private def box30243_12_gram1_right : Option (Grid 12) := box30243_12_gram1_rightRows.map Grid.ofRows
private theorem box30243_12_gram1_right_eq : splitChild? row30243Orientation.signs box30243_12_gram0_left 0 0 3 4 (-791826108512) true = box30243_12_gram1_right := by decide +kernel

private def box30243_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram1_left.bind (run row30243Orientation.signs 7 0x3184605350416430548384534031))).map Grid.toRows)
private def box30243_12_gram2_run0 : Option (Grid 12) := box30243_12_gram2_run0Rows.map Grid.ofRows
private theorem box30243_12_gram2_run0_eq : (box30243_12_gram1_left.bind (run row30243Orientation.signs 7 0x3184605350416430548384534031)) = box30243_12_gram2_run0 := by decide +kernel

private theorem box30243_12_gram2_run : box30243_12_gram1_left.bind (run row30243Orientation.signs 7 0x3184605350416430548384534031) = box30243_12_gram2_run0 :=
  box30243_12_gram2_run0_eq

private def box30243_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram2_run0 0 0 1 3 (61787388937863) false).map Grid.toRows)
private def box30243_12_gram2_left : Option (Grid 12) := box30243_12_gram2_leftRows.map Grid.ofRows
private theorem box30243_12_gram2_left_eq : splitChild? row30243Orientation.signs box30243_12_gram2_run0 0 0 1 3 (61787388937863) false = box30243_12_gram2_left := by decide +kernel

private def box30243_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram2_run0 0 0 1 3 (61787388937863) true).map Grid.toRows)
private def box30243_12_gram2_right : Option (Grid 12) := box30243_12_gram2_rightRows.map Grid.ofRows
private theorem box30243_12_gram2_right_eq : splitChild? row30243Orientation.signs box30243_12_gram2_run0 0 0 1 3 (61787388937863) true = box30243_12_gram2_right := by decide +kernel

private def box30243_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram2_left.bind (run row30243Orientation.signs 26 0x64a8a681608464a8a1848031217064bab4978175845374537153a681648143818175a18474837183845381537153543140316130))).map Grid.toRows)
private def box30243_12_gram3_run0 : Option (Grid 12) := box30243_12_gram3_run0Rows.map Grid.ofRows
private theorem box30243_12_gram3_run0_eq : (box30243_12_gram2_left.bind (run row30243Orientation.signs 26 0x64a8a681608464a8a1848031217064bab4978175845374537153a681648143818175a18474837183845381537153543140316130)) = box30243_12_gram3_run0 := by decide +kernel

private theorem box30243_12_gram3_run : box30243_12_gram2_left.bind (run row30243Orientation.signs 26 0x64a8a681608464a8a1848031217064bab4978175845374537153a681648143818175a18474837183845381537153543140316130) = box30243_12_gram3_run0 :=
  box30243_12_gram3_run0_eq

private def box30243_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram3_run0 0 0 3 4 (-33383047754268) false).map Grid.toRows)
private def box30243_12_gram3_left : Option (Grid 12) := box30243_12_gram3_leftRows.map Grid.ofRows
private theorem box30243_12_gram3_left_eq : splitChild? row30243Orientation.signs box30243_12_gram3_run0 0 0 3 4 (-33383047754268) false = box30243_12_gram3_left := by decide +kernel

private def box30243_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram3_run0 0 0 3 4 (-33383047754268) true).map Grid.toRows)
private def box30243_12_gram3_right : Option (Grid 12) := box30243_12_gram3_rightRows.map Grid.ofRows
private theorem box30243_12_gram3_right_eq : splitChild? row30243Orientation.signs box30243_12_gram3_run0 0 0 3 4 (-33383047754268) true = box30243_12_gram3_right := by decide +kernel

private def box30243_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram3_left.bind (run row30243Orientation.signs 10 0x43616431612064a861a8a1846084845354314031))).map Grid.toRows)
private def box30243_12_gram4_run0 : Option (Grid 12) := box30243_12_gram4_run0Rows.map Grid.ofRows
private theorem box30243_12_gram4_run0_eq : (box30243_12_gram3_left.bind (run row30243Orientation.signs 10 0x43616431612064a861a8a1846084845354314031)) = box30243_12_gram4_run0 := by decide +kernel

private theorem box30243_12_gram4_run : box30243_12_gram3_left.bind (run row30243Orientation.signs 10 0x43616431612064a861a8a1846084845354314031) = box30243_12_gram4_run0 :=
  box30243_12_gram4_run0_eq

def box30243_12_gram4 : Tree 12 := .close 10 0x43616431612064a861a8a1846084845354314031
private theorem box30243_12_gram4_checked : box30243_12_gram4.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram3_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram4_run (by decide +kernel)

private def box30243_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram3_right.bind (run row30243Orientation.signs 32 0x6143615265424361425165316431543164bab4974286826531648643654361436152a681863165316431427064a8a1868643654361436152a6816431612064a8a186a184608440638453745386436543a681643154316120))).map Grid.toRows)
private def box30243_12_gram5_run0 : Option (Grid 12) := box30243_12_gram5_run0Rows.map Grid.ofRows
private theorem box30243_12_gram5_run0_eq : (box30243_12_gram3_right.bind (run row30243Orientation.signs 32 0x6143615265424361425165316431543164bab4974286826531648643654361436152a681863165316431427064a8a1868643654361436152a6816431612064a8a186a184608440638453745386436543a681643154316120)) = box30243_12_gram5_run0 := by decide +kernel

private def box30243_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram5_run0.bind (run row30243Orientation.signs 12 0x6143615265424361425165316431543164bab49742868265))).map Grid.toRows)
private def box30243_12_gram5_run32 : Option (Grid 12) := box30243_12_gram5_run32Rows.map Grid.ofRows
private theorem box30243_12_gram5_run32_eq : (box30243_12_gram5_run0.bind (run row30243Orientation.signs 12 0x6143615265424361425165316431543164bab49742868265)) = box30243_12_gram5_run32 := by decide +kernel

private theorem box30243_12_gram5_run : box30243_12_gram3_right.bind (run row30243Orientation.signs 44 0x6143615265424361425165316431543164bab4974286826531648643654361436152a681863165316431427064a8a1868643654361436152a6816431612064a8a186a184608440638453745386436543a681643154316120) = box30243_12_gram5_run32 :=
  run_from_eq row30243Orientation.signs 32 12 0x6143615265424361425165316431543164bab4974286826531648643654361436152a681863165316431427064a8a1868643654361436152a6816431612064a8a186a184608440638453745386436543a681643154316120 box30243_12_gram5_run0_eq (box30243_12_gram5_run32_eq)

def box30243_12_gram5 : Tree 12 := .close 44 0x6143615265424361425165316431543164bab4974286826531648643654361436152a681863165316431427064a8a1868643654361436152a6816431612064a8a186a184608440638453745386436543a681643154316120
private theorem box30243_12_gram5_checked : box30243_12_gram5.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram3_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram5_run (by decide +kernel)

def box30243_12_gram3 : Tree 12 := .split 26 0x64a8a681608464a8a1848031217064bab4978175845374537153a681648143818175a18474837183845381537153543140316130 3 4 (-33383047754268) box30243_12_gram4 box30243_12_gram5
private theorem box30243_12_gram3_checked : box30243_12_gram3.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram3_run box30243_12_gram3_left_eq box30243_12_gram3_right_eq box30243_12_gram4_checked box30243_12_gram5_checked

private def box30243_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a1848653845364538143a6814381653154316130))).map Grid.toRows)
private def box30243_12_gram6_run0 : Option (Grid 12) := box30243_12_gram6_run0Rows.map Grid.ofRows
private theorem box30243_12_gram6_run0_eq : (box30243_12_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a1848653845364538143a6814381653154316130)) = box30243_12_gram6_run0 := by decide +kernel

private theorem box30243_12_gram6_run : box30243_12_gram2_right.bind (run row30243Orientation.signs 13 0xa18686a4a684a1848653845364538143a6814381653154316130) = box30243_12_gram6_run0 :=
  box30243_12_gram6_run0_eq

def box30243_12_gram6 : Tree 12 := .close 13 0xa18686a4a684a1848653845364538143a6814381653154316130
private theorem box30243_12_gram6_checked : box30243_12_gram6.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram2_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram6_run (by decide +kernel)

def box30243_12_gram2 : Tree 12 := .split 7 0x3184605350416430548384534031 1 3 (61787388937863) box30243_12_gram3 box30243_12_gram6
private theorem box30243_12_gram2_checked : box30243_12_gram2.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram2_run box30243_12_gram2_left_eq box30243_12_gram2_right_eq box30243_12_gram3_checked box30243_12_gram6_checked

private theorem box30243_12_gram7_run : box30243_12_gram1_right.bind (run row30243Orientation.signs 0 0x0) = box30243_12_gram1_right :=
  run_from_zero row30243Orientation.signs 0 box30243_12_gram1_right

private def box30243_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram1_right 0 0 1 3 (83287986291818) false).map Grid.toRows)
private def box30243_12_gram7_left : Option (Grid 12) := box30243_12_gram7_leftRows.map Grid.ofRows
private theorem box30243_12_gram7_left_eq : splitChild? row30243Orientation.signs box30243_12_gram1_right 0 0 1 3 (83287986291818) false = box30243_12_gram7_left := by decide +kernel

private def box30243_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram1_right 0 0 1 3 (83287986291818) true).map Grid.toRows)
private def box30243_12_gram7_right : Option (Grid 12) := box30243_12_gram7_rightRows.map Grid.ofRows
private theorem box30243_12_gram7_right_eq : splitChild? row30243Orientation.signs box30243_12_gram1_right 0 0 1 3 (83287986291818) true = box30243_12_gram7_right := by decide +kernel

private def box30243_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram7_left.bind (run row30243Orientation.signs 1 0x7183))).map Grid.toRows)
private def box30243_12_gram8_run0 : Option (Grid 12) := box30243_12_gram8_run0Rows.map Grid.ofRows
private theorem box30243_12_gram8_run0_eq : (box30243_12_gram7_left.bind (run row30243Orientation.signs 1 0x7183)) = box30243_12_gram8_run0 := by decide +kernel

private theorem box30243_12_gram8_run : box30243_12_gram7_left.bind (run row30243Orientation.signs 1 0x7183) = box30243_12_gram8_run0 :=
  box30243_12_gram8_run0_eq

private def box30243_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram8_run0 0 0 3 4 (34105236564346) false).map Grid.toRows)
private def box30243_12_gram8_left : Option (Grid 12) := box30243_12_gram8_leftRows.map Grid.ofRows
private theorem box30243_12_gram8_left_eq : splitChild? row30243Orientation.signs box30243_12_gram8_run0 0 0 3 4 (34105236564346) false = box30243_12_gram8_left := by decide +kernel

private def box30243_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram8_run0 0 0 3 4 (34105236564346) true).map Grid.toRows)
private def box30243_12_gram8_right : Option (Grid 12) := box30243_12_gram8_rightRows.map Grid.ofRows
private theorem box30243_12_gram8_right_eq : splitChild? row30243Orientation.signs box30243_12_gram8_run0 0 0 3 4 (34105236564346) true = box30243_12_gram8_right := by decide +kernel

private theorem box30243_12_gram9_run : box30243_12_gram8_left.bind (run row30243Orientation.signs 0 0x0) = box30243_12_gram8_left :=
  run_from_zero row30243Orientation.signs 0 box30243_12_gram8_left

private def box30243_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram8_left 0 0 1 3 (54938073888138) false).map Grid.toRows)
private def box30243_12_gram9_left : Option (Grid 12) := box30243_12_gram9_leftRows.map Grid.ofRows
private theorem box30243_12_gram9_left_eq : splitChild? row30243Orientation.signs box30243_12_gram8_left 0 0 1 3 (54938073888138) false = box30243_12_gram9_left := by decide +kernel

private def box30243_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram8_left 0 0 1 3 (54938073888138) true).map Grid.toRows)
private def box30243_12_gram9_right : Option (Grid 12) := box30243_12_gram9_rightRows.map Grid.ofRows
private theorem box30243_12_gram9_right_eq : splitChild? row30243Orientation.signs box30243_12_gram8_left 0 0 1 3 (54938073888138) true = box30243_12_gram9_right := by decide +kernel

private def box30243_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram9_left.bind (run row30243Orientation.signs 9 0x217064308175938484537153543140316130))).map Grid.toRows)
private def box30243_12_gram10_run0 : Option (Grid 12) := box30243_12_gram10_run0Rows.map Grid.ofRows
private theorem box30243_12_gram10_run0_eq : (box30243_12_gram9_left.bind (run row30243Orientation.signs 9 0x217064308175938484537153543140316130)) = box30243_12_gram10_run0 := by decide +kernel

private theorem box30243_12_gram10_run : box30243_12_gram9_left.bind (run row30243Orientation.signs 9 0x217064308175938484537153543140316130) = box30243_12_gram10_run0 :=
  box30243_12_gram10_run0_eq

private def box30243_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram10_run0 0 0 3 4 (16656705227917) false).map Grid.toRows)
private def box30243_12_gram10_left : Option (Grid 12) := box30243_12_gram10_leftRows.map Grid.ofRows
private theorem box30243_12_gram10_left_eq : splitChild? row30243Orientation.signs box30243_12_gram10_run0 0 0 3 4 (16656705227917) false = box30243_12_gram10_left := by decide +kernel

private def box30243_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram10_run0 0 0 3 4 (16656705227917) true).map Grid.toRows)
private def box30243_12_gram10_right : Option (Grid 12) := box30243_12_gram10_rightRows.map Grid.ofRows
private theorem box30243_12_gram10_right_eq : splitChild? row30243Orientation.signs box30243_12_gram10_run0 0 0 3 4 (16656705227917) true = box30243_12_gram10_right := by decide +kernel

private def box30243_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram10_left.bind (run row30243Orientation.signs 32 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631653164a8a2b6b286a1868265a354a573406386436543614360436152a68164a860538643654364bab7a4a354a681b497a574a174845374535043643154314031))).map Grid.toRows)
private def box30243_12_gram11_run0 : Option (Grid 12) := box30243_12_gram11_run0Rows.map Grid.ofRows
private theorem box30243_12_gram11_run0_eq : (box30243_12_gram10_left.bind (run row30243Orientation.signs 32 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631653164a8a2b6b286a1868265a354a573406386436543614360436152a68164a860538643654364bab7a4a354a681b497a574a174845374535043643154314031)) = box30243_12_gram11_run0 := by decide +kernel

private def box30243_12_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram11_run0.bind (run row30243Orientation.signs 32 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631))).map Grid.toRows)
private def box30243_12_gram11_run32 : Option (Grid 12) := box30243_12_gram11_run32Rows.map Grid.ofRows
private theorem box30243_12_gram11_run32_eq : (box30243_12_gram11_run0.bind (run row30243Orientation.signs 32 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631)) = box30243_12_gram11_run32 := by decide +kernel

private def box30243_12_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram11_run32.bind (run row30243Orientation.signs 7 0x76a47463765364536542421064ba))).map Grid.toRows)
private def box30243_12_gram11_run64 : Option (Grid 12) := box30243_12_gram11_run64Rows.map Grid.ofRows
private theorem box30243_12_gram11_run64_eq : (box30243_12_gram11_run32.bind (run row30243Orientation.signs 7 0x76a47463765364536542421064ba)) = box30243_12_gram11_run64 := by decide +kernel

private theorem box30243_12_gram11_run : box30243_12_gram10_left.bind (run row30243Orientation.signs 71 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631653164a8a2b6b286a1868265a354a573406386436543614360436152a68164a860538643654364bab7a4a354a681b497a574a174845374535043643154314031) = box30243_12_gram11_run64 :=
  run_from_eq row30243Orientation.signs 32 39 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631653164a8a2b6b286a1868265a354a573406386436543614360436152a68164a860538643654364bab7a4a354a681b497a574a174845374535043643154314031 box30243_12_gram11_run0_eq (run_from_eq row30243Orientation.signs 32 7 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631 box30243_12_gram11_run32_eq (box30243_12_gram11_run64_eq))

def box30243_12_gram11 : Tree 12 := .close 71 0x76a47463765364536542421064ba42a7a286b476826576a4a67386737653405376436543504350626052654264314270421064baa354a57370534053654360435043506261526052a681a2818631653164a8a2b6b286a1868265a354a573406386436543614360436152a68164a860538643654364bab7a4a354a681b497a574a174845374535043643154314031
private theorem box30243_12_gram11_checked : box30243_12_gram11.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram11_run (by decide +kernel)

private def box30243_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram10_right.bind (run row30243Orientation.signs 20 0xa354914393819143938191439381914393819143938191439381a574a17474536053914350435431))).map Grid.toRows)
private def box30243_12_gram12_run0 : Option (Grid 12) := box30243_12_gram12_run0Rows.map Grid.ofRows
private theorem box30243_12_gram12_run0_eq : (box30243_12_gram10_right.bind (run row30243Orientation.signs 20 0xa354914393819143938191439381914393819143938191439381a574a17474536053914350435431)) = box30243_12_gram12_run0 := by decide +kernel

private theorem box30243_12_gram12_run : box30243_12_gram10_right.bind (run row30243Orientation.signs 20 0xa354914393819143938191439381914393819143938191439381a574a17474536053914350435431) = box30243_12_gram12_run0 :=
  box30243_12_gram12_run0_eq

private def box30243_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram12_run0 0 0 1 3 (40763117686298) false).map Grid.toRows)
private def box30243_12_gram12_left : Option (Grid 12) := box30243_12_gram12_leftRows.map Grid.ofRows
private theorem box30243_12_gram12_left_eq : splitChild? row30243Orientation.signs box30243_12_gram12_run0 0 0 1 3 (40763117686298) false = box30243_12_gram12_left := by decide +kernel

private def box30243_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram12_run0 0 0 1 3 (40763117686298) true).map Grid.toRows)
private def box30243_12_gram12_right : Option (Grid 12) := box30243_12_gram12_rightRows.map Grid.ofRows
private theorem box30243_12_gram12_right_eq : splitChild? row30243Orientation.signs box30243_12_gram12_run0 0 0 1 3 (40763117686298) true = box30243_12_gram12_right := by decide +kernel

private def box30243_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram12_left.bind (run row30243Orientation.signs 32 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254654391436043a981a681968193816081704196318631643142318031217064ba61a8b4978175a574a1743254a154745371539143a68193814251543140316130))).map Grid.toRows)
private def box30243_12_gram13_run0 : Option (Grid 12) := box30243_12_gram13_run0Rows.map Grid.ofRows
private theorem box30243_12_gram13_run0_eq : (box30243_12_gram12_left.bind (run row30243Orientation.signs 32 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254654391436043a981a681968193816081704196318631643142318031217064ba61a8b4978175a574a1743254a154745371539143a68193814251543140316130)) = box30243_12_gram13_run0 := by decide +kernel

private def box30243_12_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram13_run0.bind (run row30243Orientation.signs 21 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254))).map Grid.toRows)
private def box30243_12_gram13_run32 : Option (Grid 12) := box30243_12_gram13_run32Rows.map Grid.ofRows
private theorem box30243_12_gram13_run32_eq : (box30243_12_gram13_run0.bind (run row30243Orientation.signs 21 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254)) = box30243_12_gram13_run32 := by decide +kernel

private theorem box30243_12_gram13_run : box30243_12_gram12_left.bind (run row30243Orientation.signs 53 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254654391436043a981a681968193816081704196318631643142318031217064ba61a8b4978175a574a1743254a154745371539143a68193814251543140316130) = box30243_12_gram13_run32 :=
  run_from_eq row30243Orientation.signs 32 21 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254654391436043a981a681968193816081704196318631643142318031217064ba61a8b4978175a574a1743254a154745371539143a68193814251543140316130 box30243_12_gram13_run0_eq (box30243_12_gram13_run32_eq)

def box30243_12_gram13 : Tree 12 := .close 53 0xa9b6a973a67396737653764365436542978193816431423142702170612096ba64baa6b9a9b6a3543254654391436043a981a681968193816081704196318631643142318031217064ba61a8b4978175a574a1743254a154745371539143a68193814251543140316130
private theorem box30243_12_gram13_checked : box30243_12_gram13.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram13_run (by decide +kernel)

private def box30243_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram12_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130))).map Grid.toRows)
private def box30243_12_gram14_run0 : Option (Grid 12) := box30243_12_gram14_run0Rows.map Grid.ofRows
private theorem box30243_12_gram14_run0_eq : (box30243_12_gram12_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130)) = box30243_12_gram14_run0 := by decide +kernel

private theorem box30243_12_gram14_run : box30243_12_gram12_right.bind (run row30243Orientation.signs 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130) = box30243_12_gram14_run0 :=
  box30243_12_gram14_run0_eq

def box30243_12_gram14 : Tree 12 := .close 13 0x64baa6b9b4a9a9b6a673967376537643a9819381653164316130
private theorem box30243_12_gram14_checked : box30243_12_gram14.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram14_run (by decide +kernel)

def box30243_12_gram12 : Tree 12 := .split 20 0xa354914393819143938191439381914393819143938191439381a574a17474536053914350435431 1 3 (40763117686298) box30243_12_gram13 box30243_12_gram14
private theorem box30243_12_gram12_checked : box30243_12_gram12.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram12_run box30243_12_gram12_left_eq box30243_12_gram12_right_eq box30243_12_gram13_checked box30243_12_gram14_checked

def box30243_12_gram10 : Tree 12 := .split 9 0x217064308175938484537153543140316130 3 4 (16656705227917) box30243_12_gram11 box30243_12_gram12
private theorem box30243_12_gram10_checked : box30243_12_gram10.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram9_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram10_run box30243_12_gram10_left_eq box30243_12_gram10_right_eq box30243_12_gram11_checked box30243_12_gram12_checked

private def box30243_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram9_right.bind (run row30243Orientation.signs 32 0x5473543174a03140431040a7a086a084a6738673706376537681a0816081a341a041653180316130a1868175a174608384537453715361535431803140316130))).map Grid.toRows)
private def box30243_12_gram15_run0 : Option (Grid 12) := box30243_12_gram15_run0Rows.map Grid.ofRows
private theorem box30243_12_gram15_run0_eq : (box30243_12_gram9_right.bind (run row30243Orientation.signs 32 0x5473543174a03140431040a7a086a084a6738673706376537681a0816081a341a041653180316130a1868175a174608384537453715361535431803140316130)) = box30243_12_gram15_run0 := by decide +kernel

private theorem box30243_12_gram15_run : box30243_12_gram9_right.bind (run row30243Orientation.signs 32 0x5473543174a03140431040a7a086a084a6738673706376537681a0816081a341a041653180316130a1868175a174608384537453715361535431803140316130) = box30243_12_gram15_run0 :=
  box30243_12_gram15_run0_eq

def box30243_12_gram15 : Tree 12 := .close 32 0x5473543174a03140431040a7a086a084a6738673706376537681a0816081a341a041653180316130a1868175a174608384537453715361535431803140316130
private theorem box30243_12_gram15_checked : box30243_12_gram15.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram15_run (by decide +kernel)

def box30243_12_gram9 : Tree 12 := .split 0 0x0 1 3 (54938073888138) box30243_12_gram10 box30243_12_gram15
private theorem box30243_12_gram9_checked : box30243_12_gram9.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram9_run box30243_12_gram9_left_eq box30243_12_gram9_right_eq box30243_12_gram10_checked box30243_12_gram15_checked

private def box30243_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram8_right.bind (run row30243Orientation.signs 2 0x64304031))).map Grid.toRows)
private def box30243_12_gram16_run0 : Option (Grid 12) := box30243_12_gram16_run0Rows.map Grid.ofRows
private theorem box30243_12_gram16_run0_eq : (box30243_12_gram8_right.bind (run row30243Orientation.signs 2 0x64304031)) = box30243_12_gram16_run0 := by decide +kernel

private theorem box30243_12_gram16_run : box30243_12_gram8_right.bind (run row30243Orientation.signs 2 0x64304031) = box30243_12_gram16_run0 :=
  box30243_12_gram16_run0_eq

private def box30243_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram16_run0 0 0 1 3 (54938073888138) false).map Grid.toRows)
private def box30243_12_gram16_left : Option (Grid 12) := box30243_12_gram16_leftRows.map Grid.ofRows
private theorem box30243_12_gram16_left_eq : splitChild? row30243Orientation.signs box30243_12_gram16_run0 0 0 1 3 (54938073888138) false = box30243_12_gram16_left := by decide +kernel

private def box30243_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram16_run0 0 0 1 3 (54938073888138) true).map Grid.toRows)
private def box30243_12_gram16_right : Option (Grid 12) := box30243_12_gram16_rightRows.map Grid.ofRows
private theorem box30243_12_gram16_right_eq : splitChild? row30243Orientation.signs box30243_12_gram16_run0 0 0 1 3 (54938073888138) true = box30243_12_gram16_right := by decide +kernel

private def box30243_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram16_left.bind (run row30243Orientation.signs 5 0x21708175918484537153))).map Grid.toRows)
private def box30243_12_gram17_run0 : Option (Grid 12) := box30243_12_gram17_run0Rows.map Grid.ofRows
private theorem box30243_12_gram17_run0_eq : (box30243_12_gram16_left.bind (run row30243Orientation.signs 5 0x21708175918484537153)) = box30243_12_gram17_run0 := by decide +kernel

private theorem box30243_12_gram17_run : box30243_12_gram16_left.bind (run row30243Orientation.signs 5 0x21708175918484537153) = box30243_12_gram17_run0 :=
  box30243_12_gram17_run0_eq

private def box30243_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram17_run0 0 0 3 4 (51553767900775) false).map Grid.toRows)
private def box30243_12_gram17_left : Option (Grid 12) := box30243_12_gram17_leftRows.map Grid.ofRows
private theorem box30243_12_gram17_left_eq : splitChild? row30243Orientation.signs box30243_12_gram17_run0 0 0 3 4 (51553767900775) false = box30243_12_gram17_left := by decide +kernel

private def box30243_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram17_run0 0 0 3 4 (51553767900775) true).map Grid.toRows)
private def box30243_12_gram17_right : Option (Grid 12) := box30243_12_gram17_rightRows.map Grid.ofRows
private theorem box30243_12_gram17_right_eq : splitChild? row30243Orientation.signs box30243_12_gram17_run0 0 0 3 4 (51553767900775) true = box30243_12_gram17_right := by decide +kernel

private def box30243_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram17_left.bind (run row30243Orientation.signs 20 0x91439381914393819143938191439381a35491439381a574a1747453605391435043938154314031))).map Grid.toRows)
private def box30243_12_gram18_run0 : Option (Grid 12) := box30243_12_gram18_run0Rows.map Grid.ofRows
private theorem box30243_12_gram18_run0_eq : (box30243_12_gram17_left.bind (run row30243Orientation.signs 20 0x91439381914393819143938191439381a35491439381a574a1747453605391435043938154314031)) = box30243_12_gram18_run0 := by decide +kernel

private theorem box30243_12_gram18_run : box30243_12_gram17_left.bind (run row30243Orientation.signs 20 0x91439381914393819143938191439381a35491439381a574a1747453605391435043938154314031) = box30243_12_gram18_run0 :=
  box30243_12_gram18_run0_eq

private def box30243_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram18_run0 0 0 1 3 (40763117686298) false).map Grid.toRows)
private def box30243_12_gram18_left : Option (Grid 12) := box30243_12_gram18_leftRows.map Grid.ofRows
private theorem box30243_12_gram18_left_eq : splitChild? row30243Orientation.signs box30243_12_gram18_run0 0 0 1 3 (40763117686298) false = box30243_12_gram18_left := by decide +kernel

private def box30243_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram18_run0 0 0 1 3 (40763117686298) true).map Grid.toRows)
private def box30243_12_gram18_right : Option (Grid 12) := box30243_12_gram18_rightRows.map Grid.ofRows
private theorem box30243_12_gram18_right_eq : splitChild? row30243Orientation.signs box30243_12_gram18_run0 0 0 1 3 (40763117686298) true = box30243_12_gram18_right := by decide +kernel

private def box30243_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram18_left.bind (run row30243Orientation.signs 32 0x9631612096baa6b961a860a8a9b6a9739781a68193819631863196baa6b961a8a9b6a086a974a3549143a9819781a6819381a341a0419631863180318175a574a1747453715391439381543140316130))).map Grid.toRows)
private def box30243_12_gram19_run0 : Option (Grid 12) := box30243_12_gram19_run0Rows.map Grid.ofRows
private theorem box30243_12_gram19_run0_eq : (box30243_12_gram18_left.bind (run row30243Orientation.signs 32 0x9631612096baa6b961a860a8a9b6a9739781a68193819631863196baa6b961a8a9b6a086a974a3549143a9819781a6819381a341a0419631863180318175a574a1747453715391439381543140316130)) = box30243_12_gram19_run0 := by decide +kernel

private def box30243_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram19_run0.bind (run row30243Orientation.signs 8 0x9631612096baa6b961a860a8a9b6a973))).map Grid.toRows)
private def box30243_12_gram19_run32 : Option (Grid 12) := box30243_12_gram19_run32Rows.map Grid.ofRows
private theorem box30243_12_gram19_run32_eq : (box30243_12_gram19_run0.bind (run row30243Orientation.signs 8 0x9631612096baa6b961a860a8a9b6a973)) = box30243_12_gram19_run32 := by decide +kernel

private theorem box30243_12_gram19_run : box30243_12_gram18_left.bind (run row30243Orientation.signs 40 0x9631612096baa6b961a860a8a9b6a9739781a68193819631863196baa6b961a8a9b6a086a974a3549143a9819781a6819381a341a0419631863180318175a574a1747453715391439381543140316130) = box30243_12_gram19_run32 :=
  run_from_eq row30243Orientation.signs 32 8 0x9631612096baa6b961a860a8a9b6a9739781a68193819631863196baa6b961a8a9b6a086a974a3549143a9819781a6819381a341a0419631863180318175a574a1747453715391439381543140316130 box30243_12_gram19_run0_eq (box30243_12_gram19_run32_eq)

def box30243_12_gram19 : Tree 12 := .close 40 0x9631612096baa6b961a860a8a9b6a9739781a68193819631863196baa6b961a8a9b6a086a974a3549143a9819781a6819381a341a0419631863180318175a574a1747453715391439381543140316130
private theorem box30243_12_gram19_checked : box30243_12_gram19.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram19_run (by decide +kernel)

private def box30243_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram18_right.bind (run row30243Orientation.signs 28 0xa861a8706130a6b9a9b6a186a0868175a174a074a054a67396738673a0637063765374537153a98176819381608165315431803140316130))).map Grid.toRows)
private def box30243_12_gram20_run0 : Option (Grid 12) := box30243_12_gram20_run0Rows.map Grid.ofRows
private theorem box30243_12_gram20_run0_eq : (box30243_12_gram18_right.bind (run row30243Orientation.signs 28 0xa861a8706130a6b9a9b6a186a0868175a174a074a054a67396738673a0637063765374537153a98176819381608165315431803140316130)) = box30243_12_gram20_run0 := by decide +kernel

private theorem box30243_12_gram20_run : box30243_12_gram18_right.bind (run row30243Orientation.signs 28 0xa861a8706130a6b9a9b6a186a0868175a174a074a054a67396738673a0637063765374537153a98176819381608165315431803140316130) = box30243_12_gram20_run0 :=
  box30243_12_gram20_run0_eq

def box30243_12_gram20 : Tree 12 := .close 28 0xa861a8706130a6b9a9b6a186a0868175a174a074a054a67396738673a0637063765374537153a98176819381608165315431803140316130
private theorem box30243_12_gram20_checked : box30243_12_gram20.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram20_run (by decide +kernel)

def box30243_12_gram18 : Tree 12 := .split 20 0x91439381914393819143938191439381a35491439381a574a1747453605391435043938154314031 1 3 (40763117686298) box30243_12_gram19 box30243_12_gram20
private theorem box30243_12_gram18_checked : box30243_12_gram18.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram18_run box30243_12_gram18_left_eq box30243_12_gram18_right_eq box30243_12_gram19_checked box30243_12_gram20_checked

private def box30243_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram17_right.bind (run row30243Orientation.signs 19 0x9143a98193819143938191439381914393819143938191439381a15460539143504393815431))).map Grid.toRows)
private def box30243_12_gram21_run0 : Option (Grid 12) := box30243_12_gram21_run0Rows.map Grid.ofRows
private theorem box30243_12_gram21_run0_eq : (box30243_12_gram17_right.bind (run row30243Orientation.signs 19 0x9143a98193819143938191439381914393819143938191439381a15460539143504393815431)) = box30243_12_gram21_run0 := by decide +kernel

private theorem box30243_12_gram21_run : box30243_12_gram17_right.bind (run row30243Orientation.signs 19 0x9143a98193819143938191439381914393819143938191439381a15460539143504393815431) = box30243_12_gram21_run0 :=
  box30243_12_gram21_run0_eq

private def box30243_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram21_run0 0 0 1 3 (40763117686298) false).map Grid.toRows)
private def box30243_12_gram21_left : Option (Grid 12) := box30243_12_gram21_leftRows.map Grid.ofRows
private theorem box30243_12_gram21_left_eq : splitChild? row30243Orientation.signs box30243_12_gram21_run0 0 0 1 3 (40763117686298) false = box30243_12_gram21_left := by decide +kernel

private def box30243_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram21_run0 0 0 1 3 (40763117686298) true).map Grid.toRows)
private def box30243_12_gram21_right : Option (Grid 12) := box30243_12_gram21_rightRows.map Grid.ofRows
private theorem box30243_12_gram21_right_eq : splitChild? row30243Orientation.signs box30243_12_gram21_run0 0 0 1 3 (40763117686298) true = box30243_12_gram21_right := by decide +kernel

private def box30243_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram21_left.bind (run row30243Orientation.signs 32 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973954391439781938196319531a6b9a984a354a973914384919781a6819381a341a04196318631803142108175a574a17484537453715391439381543140316130))).map Grid.toRows)
private def box30243_12_gram22_run0 : Option (Grid 12) := box30243_12_gram22_run0Rows.map Grid.ofRows
private theorem box30243_12_gram22_run0_eq : (box30243_12_gram21_left.bind (run row30243Orientation.signs 32 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973954391439781938196319531a6b9a984a354a973914384919781a6819381a341a04196318631803142108175a574a17484537453715391439381543140316130)) = box30243_12_gram22_run0 := by decide +kernel

private def box30243_12_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram22_run0.bind (run row30243Orientation.signs 30 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973))).map Grid.toRows)
private def box30243_12_gram22_run32 : Option (Grid 12) := box30243_12_gram22_run32Rows.map Grid.ofRows
private theorem box30243_12_gram22_run32_eq : (box30243_12_gram22_run0.bind (run row30243Orientation.signs 30 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973)) = box30243_12_gram22_run32 := by decide +kernel

private theorem box30243_12_gram22_run : box30243_12_gram21_left.bind (run row30243Orientation.signs 62 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973954391439781938196319531a6b9a984a354a973914384919781a6819381a341a04196318631803142108175a574a17484537453715391439381543140316130) = box30243_12_gram22_run32 :=
  run_from_eq row30243Orientation.signs 32 30 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973954391439781938196319531a6b9a984a354a973914384919781a6819381a341a04196318631803142108175a574a17484537453715391439381543140316130 box30243_12_gram22_run0_eq (box30243_12_gram22_run32_eq)

def box30243_12_gram22 : Tree 12 := .close 62 0x76a4a673765364536543654276818631653164314270612064baa6b9b4a961a860a8a9b6a394a974709390819631903196baa6b9a9b69785a974a973954391439781938196319531a6b9a984a354a973914384919781a6819381a341a04196318631803142108175a574a17484537453715391439381543140316130
private theorem box30243_12_gram22_checked : box30243_12_gram22.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram22_run (by decide +kernel)

private def box30243_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram21_right.bind (run row30243Orientation.signs 32 0xa097a9b6a086967370637653904360529781a6819381a0416531903150316130a6b9a9b6a1868175a17460839673867376537453715391435043a6817681938165315431803140316130))).map Grid.toRows)
private def box30243_12_gram23_run0 : Option (Grid 12) := box30243_12_gram23_run0Rows.map Grid.ofRows
private theorem box30243_12_gram23_run0_eq : (box30243_12_gram21_right.bind (run row30243Orientation.signs 32 0xa097a9b6a086967370637653904360529781a6819381a0416531903150316130a6b9a9b6a1868175a17460839673867376537453715391435043a6817681938165315431803140316130)) = box30243_12_gram23_run0 := by decide +kernel

private def box30243_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram23_run0.bind (run row30243Orientation.signs 5 0xa097a9b6a08696737063))).map Grid.toRows)
private def box30243_12_gram23_run32 : Option (Grid 12) := box30243_12_gram23_run32Rows.map Grid.ofRows
private theorem box30243_12_gram23_run32_eq : (box30243_12_gram23_run0.bind (run row30243Orientation.signs 5 0xa097a9b6a08696737063)) = box30243_12_gram23_run32 := by decide +kernel

private theorem box30243_12_gram23_run : box30243_12_gram21_right.bind (run row30243Orientation.signs 37 0xa097a9b6a086967370637653904360529781a6819381a0416531903150316130a6b9a9b6a1868175a17460839673867376537453715391435043a6817681938165315431803140316130) = box30243_12_gram23_run32 :=
  run_from_eq row30243Orientation.signs 32 5 0xa097a9b6a086967370637653904360529781a6819381a0416531903150316130a6b9a9b6a1868175a17460839673867376537453715391435043a6817681938165315431803140316130 box30243_12_gram23_run0_eq (box30243_12_gram23_run32_eq)

def box30243_12_gram23 : Tree 12 := .close 37 0xa097a9b6a086967370637653904360529781a6819381a0416531903150316130a6b9a9b6a1868175a17460839673867376537453715391435043a6817681938165315431803140316130
private theorem box30243_12_gram23_checked : box30243_12_gram23.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram23_run (by decide +kernel)

def box30243_12_gram21 : Tree 12 := .split 19 0x9143a98193819143938191439381914393819143938191439381a15460539143504393815431 1 3 (40763117686298) box30243_12_gram22 box30243_12_gram23
private theorem box30243_12_gram21_checked : box30243_12_gram21.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram21_run box30243_12_gram21_left_eq box30243_12_gram21_right_eq box30243_12_gram22_checked box30243_12_gram23_checked

def box30243_12_gram17 : Tree 12 := .split 5 0x21708175918484537153 3 4 (51553767900775) box30243_12_gram18 box30243_12_gram21
private theorem box30243_12_gram17_checked : box30243_12_gram17.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram17_run box30243_12_gram17_left_eq box30243_12_gram17_right_eq box30243_12_gram18_checked box30243_12_gram21_checked

private def box30243_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram16_right.bind (run row30243Orientation.signs 22 0xb786a186a67386737653a34165316130b497a186768581757453645371536153605350436531543140316130))).map Grid.toRows)
private def box30243_12_gram24_run0 : Option (Grid 12) := box30243_12_gram24_run0Rows.map Grid.ofRows
private theorem box30243_12_gram24_run0_eq : (box30243_12_gram16_right.bind (run row30243Orientation.signs 22 0xb786a186a67386737653a34165316130b497a186768581757453645371536153605350436531543140316130)) = box30243_12_gram24_run0 := by decide +kernel

private theorem box30243_12_gram24_run : box30243_12_gram16_right.bind (run row30243Orientation.signs 22 0xb786a186a67386737653a34165316130b497a186768581757453645371536153605350436531543140316130) = box30243_12_gram24_run0 :=
  box30243_12_gram24_run0_eq

private def box30243_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram24_run0 0 0 3 4 (51553767900775) false).map Grid.toRows)
private def box30243_12_gram24_left : Option (Grid 12) := box30243_12_gram24_leftRows.map Grid.ofRows
private theorem box30243_12_gram24_left_eq : splitChild? row30243Orientation.signs box30243_12_gram24_run0 0 0 3 4 (51553767900775) false = box30243_12_gram24_left := by decide +kernel

private def box30243_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30243Orientation.signs box30243_12_gram24_run0 0 0 3 4 (51553767900775) true).map Grid.toRows)
private def box30243_12_gram24_right : Option (Grid 12) := box30243_12_gram24_rightRows.map Grid.ofRows
private theorem box30243_12_gram24_right_eq : splitChild? row30243Orientation.signs box30243_12_gram24_run0 0 0 3 4 (51553767900775) true = box30243_12_gram24_right := by decide +kernel

private def box30243_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram24_left.bind (run row30243Orientation.signs 29 0x91b6b17676a4b1a49684918471638453745361438461546164315431613064bab7a6a186b4768175317571a4a174a67374536453a34164315431))).map Grid.toRows)
private def box30243_12_gram25_run0 : Option (Grid 12) := box30243_12_gram25_run0Rows.map Grid.ofRows
private theorem box30243_12_gram25_run0_eq : (box30243_12_gram24_left.bind (run row30243Orientation.signs 29 0x91b6b17676a4b1a49684918471638453745361438461546164315431613064bab7a6a186b4768175317571a4a174a67374536453a34164315431)) = box30243_12_gram25_run0 := by decide +kernel

private theorem box30243_12_gram25_run : box30243_12_gram24_left.bind (run row30243Orientation.signs 29 0x91b6b17676a4b1a49684918471638453745361438461546164315431613064bab7a6a186b4768175317571a4a174a67374536453a34164315431) = box30243_12_gram25_run0 :=
  box30243_12_gram25_run0_eq

def box30243_12_gram25 : Tree 12 := .close 29 0x91b6b17676a4b1a49684918471638453745361438461546164315431613064bab7a6a186b4768175317571a4a174a67374536453a34164315431
private theorem box30243_12_gram25_checked : box30243_12_gram25.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box30243_12_gram25_run (by decide +kernel)

private def box30243_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram24_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431))).map Grid.toRows)
private def box30243_12_gram26_run0 : Option (Grid 12) := box30243_12_gram26_run0Rows.map Grid.ofRows
private theorem box30243_12_gram26_run0_eq : (box30243_12_gram24_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431)) = box30243_12_gram26_run0 := by decide +kernel

private theorem box30243_12_gram26_run : box30243_12_gram24_right.bind (run row30243Orientation.signs 13 0x86b99681b861b1a491439381b4769384a1748453745364535431) = box30243_12_gram26_run0 :=
  box30243_12_gram26_run0_eq

def box30243_12_gram26 : Tree 12 := .close 13 0x86b99681b861b1a491439381b4769384a1748453745364535431
private theorem box30243_12_gram26_checked : box30243_12_gram26.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram26_run (by decide +kernel)

def box30243_12_gram24 : Tree 12 := .split 22 0xb786a186a67386737653a34165316130b497a186768581757453645371536153605350436531543140316130 3 4 (51553767900775) box30243_12_gram25 box30243_12_gram26
private theorem box30243_12_gram24_checked : box30243_12_gram24.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram24_run box30243_12_gram24_left_eq box30243_12_gram24_right_eq box30243_12_gram25_checked box30243_12_gram26_checked

def box30243_12_gram16 : Tree 12 := .split 2 0x64304031 1 3 (54938073888138) box30243_12_gram17 box30243_12_gram24
private theorem box30243_12_gram16_checked : box30243_12_gram16.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram16_run box30243_12_gram16_left_eq box30243_12_gram16_right_eq box30243_12_gram17_checked box30243_12_gram24_checked

def box30243_12_gram8 : Tree 12 := .split 1 0x7183 3 4 (34105236564346) box30243_12_gram9 box30243_12_gram16
private theorem box30243_12_gram8_checked : box30243_12_gram8.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram8_run box30243_12_gram8_left_eq box30243_12_gram8_right_eq box30243_12_gram9_checked box30243_12_gram16_checked

private def box30243_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30243_12_gram7_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130))).map Grid.toRows)
private def box30243_12_gram27_run0 : Option (Grid 12) := box30243_12_gram27_run0Rows.map Grid.ofRows
private theorem box30243_12_gram27_run0_eq : (box30243_12_gram7_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130)) = box30243_12_gram27_run0 := by decide +kernel

private theorem box30243_12_gram27_run : box30243_12_gram7_right.bind (run row30243Orientation.signs 10 0x6320321021877186826571638653615365316130) = box30243_12_gram27_run0 :=
  box30243_12_gram27_run0_eq

def box30243_12_gram27 : Tree 12 := .close 10 0x6320321021877186826571638653615365316130
private theorem box30243_12_gram27_checked : box30243_12_gram27.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box30243_12_gram27_run (by decide +kernel)

def box30243_12_gram7 : Tree 12 := .split 0 0x0 1 3 (83287986291818) box30243_12_gram8 box30243_12_gram27
private theorem box30243_12_gram7_checked : box30243_12_gram7.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box30243_12_gram7_run box30243_12_gram7_left_eq box30243_12_gram7_right_eq box30243_12_gram8_checked box30243_12_gram27_checked

def box30243_12_gram1 : Tree 12 := .split 0 0x0 3 4 (-791826108512) box30243_12_gram2 box30243_12_gram7
theorem box30243_12_gram1_checked : box30243_12_gram1.checkToFrom row30243Orientation.signs (fun _ => false) box30243_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box30243_12_gram1_run box30243_12_gram1_left_eq box30243_12_gram1_right_eq box30243_12_gram2_checked box30243_12_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
