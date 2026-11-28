module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032))).map Grid.toRows)
private def box12112_30_gram349_run0 : Option (Grid 12) := box12112_30_gram349_run0Rows.map Grid.ofRows
private theorem box12112_30_gram349_run0_eq : (box12112_30_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032)) = box12112_30_gram349_run0 := by decide +kernel

private theorem box12112_30_gram349_run : box12112_30_gram331_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032) = box12112_30_gram349_run0 :=
  box12112_30_gram349_run0_eq

private def box12112_30_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram349_run0 0 0 2 8 (-142149976792584) false).map Grid.toRows)
private def box12112_30_gram349_left : Option (Grid 12) := box12112_30_gram349_leftRows.map Grid.ofRows
private theorem box12112_30_gram349_left_eq : splitChild? row12112Orientation.signs box12112_30_gram349_run0 0 0 2 8 (-142149976792584) false = box12112_30_gram349_left := by decide +kernel

private def box12112_30_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram349_run0 0 0 2 8 (-142149976792584) true).map Grid.toRows)
private def box12112_30_gram349_right : Option (Grid 12) := box12112_30_gram349_rightRows.map Grid.ofRows
private theorem box12112_30_gram349_right_eq : splitChild? row12112Orientation.signs box12112_30_gram349_run0 0 0 2 8 (-142149976792584) true = box12112_30_gram349_right := by decide +kernel

private def box12112_30_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram349_left.bind (run row12112Orientation.signs 32 0x819661946483432186908490429692869086869064808052603250328491907190314031329891837183936281528132613251327032927121304210329892867285728391837183506393628152863265328132513260324391927140317521213032989286728572839183718393628152863281325132439192717521213032989286728391837183936281528632513292712130329891839362329872859362927175217285918393629271752192867283718386328132))).map Grid.toRows)
private def box12112_30_gram350_run0 : Option (Grid 12) := box12112_30_gram350_run0Rows.map Grid.ofRows
private theorem box12112_30_gram350_run0_eq : (box12112_30_gram349_left.bind (run row12112Orientation.signs 32 0x819661946483432186908490429692869086869064808052603250328491907190314031329891837183936281528132613251327032927121304210329892867285728391837183506393628152863265328132513260324391927140317521213032989286728572839183718393628152863281325132439192717521213032989286728391837183936281528632513292712130329891839362329872859362927175217285918393629271752192867283718386328132)) = box12112_30_gram350_run0 := by decide +kernel

private def box12112_30_gram350_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram350_run0.bind (run row12112Orientation.signs 32 0x8196619464834321869084904296928690868690648080526032503284919071903140313298918371839362815281326132513270329271213042103298928672857283918371835063936281528632653281325132603243919271403175212130329892867285728391837183936281528632813251324391))).map Grid.toRows)
private def box12112_30_gram350_run32 : Option (Grid 12) := box12112_30_gram350_run32Rows.map Grid.ofRows
private theorem box12112_30_gram350_run32_eq : (box12112_30_gram350_run0.bind (run row12112Orientation.signs 32 0x8196619464834321869084904296928690868690648080526032503284919071903140313298918371839362815281326132513270329271213042103298928672857283918371835063936281528632653281325132603243919271403175212130329892867285728391837183936281528632813251324391)) = box12112_30_gram350_run32 := by decide +kernel

private def box12112_30_gram350_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram350_run32.bind (run row12112Orientation.signs 29 0x81966194648343218690849042969286908686906480805260325032849190719031403132989183718393628152813261325132703292712130))).map Grid.toRows)
private def box12112_30_gram350_run64 : Option (Grid 12) := box12112_30_gram350_run64Rows.map Grid.ofRows
private theorem box12112_30_gram350_run64_eq : (box12112_30_gram350_run32.bind (run row12112Orientation.signs 29 0x81966194648343218690849042969286908686906480805260325032849190719031403132989183718393628152813261325132703292712130)) = box12112_30_gram350_run64 := by decide +kernel

private theorem box12112_30_gram350_run : box12112_30_gram349_left.bind (run row12112Orientation.signs 93 0x819661946483432186908490429692869086869064808052603250328491907190314031329891837183936281528132613251327032927121304210329892867285728391837183506393628152863265328132513260324391927140317521213032989286728572839183718393628152863281325132439192717521213032989286728391837183936281528632513292712130329891839362329872859362927175217285918393629271752192867283718386328132) = box12112_30_gram350_run64 :=
  run_from_eq row12112Orientation.signs 32 61 0x819661946483432186908490429692869086869064808052603250328491907190314031329891837183936281528132613251327032927121304210329892867285728391837183506393628152863265328132513260324391927140317521213032989286728572839183718393628152863281325132439192717521213032989286728391837183936281528632513292712130329891839362329872859362927175217285918393629271752192867283718386328132 box12112_30_gram350_run0_eq (run_from_eq row12112Orientation.signs 32 29 0x8196619464834321869084904296928690868690648080526032503284919071903140313298918371839362815281326132513270329271213042103298928672857283918371835063936281528632653281325132603243919271403175212130329892867285728391837183936281528632813251324391 box12112_30_gram350_run32_eq (box12112_30_gram350_run64_eq))

def box12112_30_gram350 : Tree 12 := .close 93 0x819661946483432186908490429692869086869064808052603250328491907190314031329891837183936281528132613251327032927121304210329892867285728391837183506393628152863265328132513260324391927140317521213032989286728572839183718393628152863281325132439192717521213032989286728391837183936281528632513292712130329891839362329872859362927175217285918393629271752192867283718386328132
private theorem box12112_30_gram350_checked : box12112_30_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram349_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram350_run (by decide +kernel)

private theorem box12112_30_gram351_run : box12112_30_gram349_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram349_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram349_right

private def box12112_30_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram349_right 0 0 2 3 (65741698045356) false).map Grid.toRows)
private def box12112_30_gram351_left : Option (Grid 12) := box12112_30_gram351_leftRows.map Grid.ofRows
private theorem box12112_30_gram351_left_eq : splitChild? row12112Orientation.signs box12112_30_gram349_right 0 0 2 3 (65741698045356) false = box12112_30_gram351_left := by decide +kernel

private def box12112_30_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram349_right 0 0 2 3 (65741698045356) true).map Grid.toRows)
private def box12112_30_gram351_right : Option (Grid 12) := box12112_30_gram351_rightRows.map Grid.ofRows
private theorem box12112_30_gram351_right_eq : splitChild? row12112Orientation.signs box12112_30_gram349_right 0 0 2 3 (65741698045356) true = box12112_30_gram351_right := by decide +kernel

private def box12112_30_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram351_left.bind (run row12112Orientation.signs 9 0x7285752172857521b1657283813251322130))).map Grid.toRows)
private def box12112_30_gram352_run0 : Option (Grid 12) := box12112_30_gram352_run0Rows.map Grid.ofRows
private theorem box12112_30_gram352_run0_eq : (box12112_30_gram351_left.bind (run row12112Orientation.signs 9 0x7285752172857521b1657283813251322130)) = box12112_30_gram352_run0 := by decide +kernel

private theorem box12112_30_gram352_run : box12112_30_gram351_left.bind (run row12112Orientation.signs 9 0x7285752172857521b1657283813251322130) = box12112_30_gram352_run0 :=
  box12112_30_gram352_run0_eq

private def box12112_30_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram352_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram352_left : Option (Grid 12) := box12112_30_gram352_leftRows.map Grid.ofRows
private theorem box12112_30_gram352_left_eq : splitChild? row12112Orientation.signs box12112_30_gram352_run0 0 0 3 6 (10076956707081) false = box12112_30_gram352_left := by decide +kernel

private def box12112_30_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram352_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram352_right : Option (Grid 12) := box12112_30_gram352_rightRows.map Grid.ofRows
private theorem box12112_30_gram352_right_eq : splitChild? row12112Orientation.signs box12112_30_gram352_run0 0 0 3 6 (10076956707081) true = box12112_30_gram352_right := by decide +kernel

private theorem box12112_30_gram353_run : box12112_30_gram352_left.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram352_left :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram352_left

private def box12112_30_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram352_left 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram353_left : Option (Grid 12) := box12112_30_gram353_leftRows.map Grid.ofRows
private theorem box12112_30_gram353_left_eq : splitChild? row12112Orientation.signs box12112_30_gram352_left 0 0 2 8 (-130922616308686) false = box12112_30_gram353_left := by decide +kernel

private def box12112_30_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram352_left 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram353_right : Option (Grid 12) := box12112_30_gram353_rightRows.map Grid.ofRows
private theorem box12112_30_gram353_right_eq : splitChild? row12112Orientation.signs box12112_30_gram352_left 0 0 2 8 (-130922616308686) true = box12112_30_gram353_right := by decide +kernel

private def box12112_30_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram353_left.bind (run row12112Orientation.signs 7 0x7132728575217283718381528132))).map Grid.toRows)
private def box12112_30_gram354_run0 : Option (Grid 12) := box12112_30_gram354_run0Rows.map Grid.ofRows
private theorem box12112_30_gram354_run0_eq : (box12112_30_gram353_left.bind (run row12112Orientation.signs 7 0x7132728575217283718381528132)) = box12112_30_gram354_run0 := by decide +kernel

private theorem box12112_30_gram354_run : box12112_30_gram353_left.bind (run row12112Orientation.signs 7 0x7132728575217283718381528132) = box12112_30_gram354_run0 :=
  box12112_30_gram354_run0_eq

private def box12112_30_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram354_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram354_left : Option (Grid 12) := box12112_30_gram354_leftRows.map Grid.ofRows
private theorem box12112_30_gram354_left_eq : splitChild? row12112Orientation.signs box12112_30_gram354_run0 0 0 2 3 (59764143696730) false = box12112_30_gram354_left := by decide +kernel

private def box12112_30_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram354_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram354_right : Option (Grid 12) := box12112_30_gram354_rightRows.map Grid.ofRows
private theorem box12112_30_gram354_right_eq : splitChild? row12112Orientation.signs box12112_30_gram354_run0 0 0 2 3 (59764143696730) true = box12112_30_gram354_right := by decide +kernel

private def box12112_30_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram354_left.bind (run row12112Orientation.signs 30 0x619464818196918393628491927186909183936290629071928691837063936290628652815280528632763265328132613251326032503292712130))).map Grid.toRows)
private def box12112_30_gram355_run0 : Option (Grid 12) := box12112_30_gram355_run0Rows.map Grid.ofRows
private theorem box12112_30_gram355_run0_eq : (box12112_30_gram354_left.bind (run row12112Orientation.signs 30 0x619464818196918393628491927186909183936290629071928691837063936290628652815280528632763265328132613251326032503292712130)) = box12112_30_gram355_run0 := by decide +kernel

private theorem box12112_30_gram355_run : box12112_30_gram354_left.bind (run row12112Orientation.signs 30 0x619464818196918393628491927186909183936290629071928691837063936290628652815280528632763265328132613251326032503292712130) = box12112_30_gram355_run0 :=
  box12112_30_gram355_run0_eq

def box12112_30_gram355 : Tree 12 := .close 30 0x619464818196918393628491927186909183936290629071928691837063936290628652815280528632763265328132613251326032503292712130
private theorem box12112_30_gram355_checked : box12112_30_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram355_run (by decide +kernel)

private def box12112_30_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram354_right.bind (run row12112Orientation.signs 14 0x61988196918386739382936281528632763281326132513292712130))).map Grid.toRows)
private def box12112_30_gram356_run0 : Option (Grid 12) := box12112_30_gram356_run0Rows.map Grid.ofRows
private theorem box12112_30_gram356_run0_eq : (box12112_30_gram354_right.bind (run row12112Orientation.signs 14 0x61988196918386739382936281528632763281326132513292712130)) = box12112_30_gram356_run0 := by decide +kernel

private theorem box12112_30_gram356_run : box12112_30_gram354_right.bind (run row12112Orientation.signs 14 0x61988196918386739382936281528632763281326132513292712130) = box12112_30_gram356_run0 :=
  box12112_30_gram356_run0_eq

def box12112_30_gram356 : Tree 12 := .close 14 0x61988196918386739382936281528632763281326132513292712130
private theorem box12112_30_gram356_checked : box12112_30_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram356_run (by decide +kernel)

def box12112_30_gram354 : Tree 12 := .split 7 0x7132728575217283718381528132 2 3 (59764143696730) box12112_30_gram355 box12112_30_gram356
private theorem box12112_30_gram354_checked : box12112_30_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram354_run box12112_30_gram354_left_eq box12112_30_gram354_right_eq box12112_30_gram355_checked box12112_30_gram356_checked

private def box12112_30_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram353_right.bind (run row12112Orientation.signs 2 0x86526532))).map Grid.toRows)
private def box12112_30_gram357_run0 : Option (Grid 12) := box12112_30_gram357_run0Rows.map Grid.ofRows
private theorem box12112_30_gram357_run0_eq : (box12112_30_gram353_right.bind (run row12112Orientation.signs 2 0x86526532)) = box12112_30_gram357_run0 := by decide +kernel

private theorem box12112_30_gram357_run : box12112_30_gram353_right.bind (run row12112Orientation.signs 2 0x86526532) = box12112_30_gram357_run0 :=
  box12112_30_gram357_run0_eq

private def box12112_30_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram357_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram357_left : Option (Grid 12) := box12112_30_gram357_leftRows.map Grid.ofRows
private theorem box12112_30_gram357_left_eq : splitChild? row12112Orientation.signs box12112_30_gram357_run0 0 0 2 3 (59764143696730) false = box12112_30_gram357_left := by decide +kernel

private def box12112_30_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram357_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram357_right : Option (Grid 12) := box12112_30_gram357_rightRows.map Grid.ofRows
private theorem box12112_30_gram357_right_eq : splitChild? row12112Orientation.signs box12112_30_gram357_run0 0 0 2 3 (59764143696730) true = box12112_30_gram357_right := by decide +kernel

private def box12112_30_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram357_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276768372837183b2638163538286328132))).map Grid.toRows)
private def box12112_30_gram358_run0 : Option (Grid 12) := box12112_30_gram358_run0Rows.map Grid.ofRows
private theorem box12112_30_gram358_run0_eq : (box12112_30_gram357_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276768372837183b2638163538286328132)) = box12112_30_gram358_run0 := by decide +kernel

private theorem box12112_30_gram358_run : box12112_30_gram357_left.bind (run row12112Orientation.signs 22 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276768372837183b2638163538286328132) = box12112_30_gram358_run0 :=
  box12112_30_gram358_run0_eq

def box12112_30_gram358 : Tree 12 := .close 22 0x21b7b1a5a1949183b563b263b372936265327132513292719286b276768372837183b2638163538286328132
private theorem box12112_30_gram358_checked : box12112_30_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram358_run (by decide +kernel)

private def box12112_30_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram357_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263a982b3728632a3719271a251a721a1948673b263a982b372763271329271a2517283653251327285a19491837183b26353829362815281326132927175212130))).map Grid.toRows)
private def box12112_30_gram359_run0 : Option (Grid 12) := box12112_30_gram359_run0Rows.map Grid.ofRows
private theorem box12112_30_gram359_run0_eq : (box12112_30_gram357_right.bind (run row12112Orientation.signs 32 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263a982b3728632a3719271a251a721a1948673b263a982b372763271329271a2517283653251327285a19491837183b26353829362815281326132927175212130)) = box12112_30_gram359_run0 := by decide +kernel

private def box12112_30_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram359_run0.bind (run row12112Orientation.signs 20 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263))).map Grid.toRows)
private def box12112_30_gram359_run32 : Option (Grid 12) := box12112_30_gram359_run32Rows.map Grid.ofRows
private theorem box12112_30_gram359_run32_eq : (box12112_30_gram359_run0.bind (run row12112Orientation.signs 20 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263)) = box12112_30_gram359_run32 := by decide +kernel

private theorem box12112_30_gram359_run : box12112_30_gram357_right.bind (run row12112Orientation.signs 52 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263a982b3728632a3719271a251a721a1948673b263a982b372763271329271a2517283653251327285a19491837183b26353829362815281326132927175212130) = box12112_30_gram359_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263a982b3728632a3719271a251a721a1948673b263a982b372763271329271a2517283653251327285a19491837183b26353829362815281326132927175212130 box12112_30_gram359_run0_eq (box12112_30_gram359_run32_eq)

def box12112_30_gram359 : Tree 12 := .close 52 0x21baa1b6b1a5a194a6b39183b563b263a953a653a253b372b17295629362a321a3b79286a194b263a982b3728632a3719271a251a721a1948673b263a982b372763271329271a2517283653251327285a19491837183b26353829362815281326132927175212130
private theorem box12112_30_gram359_checked : box12112_30_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram359_run (by decide +kernel)

def box12112_30_gram357 : Tree 12 := .split 2 0x86526532 2 3 (59764143696730) box12112_30_gram358 box12112_30_gram359
private theorem box12112_30_gram357_checked : box12112_30_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram357_run box12112_30_gram357_left_eq box12112_30_gram357_right_eq box12112_30_gram358_checked box12112_30_gram359_checked

def box12112_30_gram353 : Tree 12 := .split 0 0x0 2 8 (-130922616308686) box12112_30_gram354 box12112_30_gram357
private theorem box12112_30_gram353_checked : box12112_30_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram353_run box12112_30_gram353_left_eq box12112_30_gram353_right_eq box12112_30_gram354_checked box12112_30_gram357_checked

private def box12112_30_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram352_right.bind (run row12112Orientation.signs 5 0x93629271918393629271))).map Grid.toRows)
private def box12112_30_gram360_run0 : Option (Grid 12) := box12112_30_gram360_run0Rows.map Grid.ofRows
private theorem box12112_30_gram360_run0_eq : (box12112_30_gram352_right.bind (run row12112Orientation.signs 5 0x93629271918393629271)) = box12112_30_gram360_run0 := by decide +kernel

private theorem box12112_30_gram360_run : box12112_30_gram352_right.bind (run row12112Orientation.signs 5 0x93629271918393629271) = box12112_30_gram360_run0 :=
  box12112_30_gram360_run0_eq

private def box12112_30_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram360_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram360_left : Option (Grid 12) := box12112_30_gram360_leftRows.map Grid.ofRows
private theorem box12112_30_gram360_left_eq : splitChild? row12112Orientation.signs box12112_30_gram360_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram360_left := by decide +kernel

private def box12112_30_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram360_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram360_right : Option (Grid 12) := box12112_30_gram360_rightRows.map Grid.ofRows
private theorem box12112_30_gram360_right_eq : splitChild? row12112Orientation.signs box12112_30_gram360_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram360_right := by decide +kernel

private def box12112_30_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram360_left.bind (run row12112Orientation.signs 14 0x7285b2637521b38772857521a194728391837183b863815286328132))).map Grid.toRows)
private def box12112_30_gram361_run0 : Option (Grid 12) := box12112_30_gram361_run0Rows.map Grid.ofRows
private theorem box12112_30_gram361_run0_eq : (box12112_30_gram360_left.bind (run row12112Orientation.signs 14 0x7285b2637521b38772857521a194728391837183b863815286328132)) = box12112_30_gram361_run0 := by decide +kernel

private theorem box12112_30_gram361_run : box12112_30_gram360_left.bind (run row12112Orientation.signs 14 0x7285b2637521b38772857521a194728391837183b863815286328132) = box12112_30_gram361_run0 :=
  box12112_30_gram361_run0_eq

private def box12112_30_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram361_run0 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram361_left : Option (Grid 12) := box12112_30_gram361_leftRows.map Grid.ofRows
private theorem box12112_30_gram361_left_eq : splitChild? row12112Orientation.signs box12112_30_gram361_run0 0 0 2 3 (59764143696730) false = box12112_30_gram361_left := by decide +kernel

private def box12112_30_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram361_run0 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram361_right : Option (Grid 12) := box12112_30_gram361_rightRows.map Grid.ofRows
private theorem box12112_30_gram361_right_eq : splitChild? row12112Orientation.signs box12112_30_gram361_run0 0 0 2 3 (59764143696730) true = box12112_30_gram361_right := by decide +kernel

private def box12112_30_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram361_left.bind (run row12112Orientation.signs 32 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263b3724031b263b372b13243919183b263b372b263b372936292719183b2634253b37293627132927154617283b263b37286528152653281327132613251322130))).map Grid.toRows)
private def box12112_30_gram362_run0 : Option (Grid 12) := box12112_30_gram362_run0Rows.map Grid.ofRows
private theorem box12112_30_gram362_run0_eq : (box12112_30_gram361_left.bind (run row12112Orientation.signs 32 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263b3724031b263b372b13243919183b263b372b263b372936292719183b2634253b37293627132927154617283b263b37286528152653281327132613251322130)) = box12112_30_gram362_run0 := by decide +kernel

private def box12112_30_gram362_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram362_run0.bind (run row12112Orientation.signs 32 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263))).map Grid.toRows)
private def box12112_30_gram362_run32 : Option (Grid 12) := box12112_30_gram362_run32Rows.map Grid.ofRows
private theorem box12112_30_gram362_run32_eq : (box12112_30_gram362_run0.bind (run row12112Orientation.signs 32 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263)) = box12112_30_gram362_run32 := by decide +kernel

private def box12112_30_gram362_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram362_run32.bind (run row12112Orientation.signs 22 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721))).map Grid.toRows)
private def box12112_30_gram362_run64 : Option (Grid 12) := box12112_30_gram362_run64Rows.map Grid.ofRows
private theorem box12112_30_gram362_run64_eq : (box12112_30_gram362_run32.bind (run row12112Orientation.signs 22 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721)) = box12112_30_gram362_run64 := by decide +kernel

private theorem box12112_30_gram362_run : box12112_30_gram361_left.bind (run row12112Orientation.signs 86 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263b3724031b263b372b13243919183b263b372b263b372936292719183b2634253b37293627132927154617283b263b37286528152653281327132613251322130) = box12112_30_gram362_run64 :=
  run_from_eq row12112Orientation.signs 32 54 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263b3724031b263b372b13243919183b263b372b263b372936292719183b2634253b37293627132927154617283b263b37286528152653281327132613251322130 box12112_30_gram362_run0_eq (run_from_eq row12112Orientation.signs 32 22 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263 box12112_30_gram362_run32_eq (box12112_30_gram362_run64_eq))

private def box12112_30_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram362_run64 0 0 3 6 (15942756206754) false).map Grid.toRows)
private def box12112_30_gram362_left : Option (Grid 12) := box12112_30_gram362_leftRows.map Grid.ofRows
private theorem box12112_30_gram362_left_eq : splitChild? row12112Orientation.signs box12112_30_gram362_run64 0 0 3 6 (15942756206754) false = box12112_30_gram362_left := by decide +kernel

private def box12112_30_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram362_run64 0 0 3 6 (15942756206754) true).map Grid.toRows)
private def box12112_30_gram362_right : Option (Grid 12) := box12112_30_gram362_rightRows.map Grid.ofRows
private theorem box12112_30_gram362_right_eq : splitChild? row12112Orientation.signs box12112_30_gram362_run64 0 0 3 6 (15942756206754) true = box12112_30_gram362_right := by decide +kernel

private def box12112_30_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram362_left.bind (run row12112Orientation.signs 32 0x206464b342b3b463b263426343b2b372b43264916481436164514251b3214321869054ba42a5b1a5918393629062b432a2b1849143919071546192869183b563b2637063b372936290628632763261326032))).map Grid.toRows)
private def box12112_30_gram363_run0 : Option (Grid 12) := box12112_30_gram363_run0Rows.map Grid.ofRows
private theorem box12112_30_gram363_run0_eq : (box12112_30_gram362_left.bind (run row12112Orientation.signs 32 0x206464b342b3b463b263426343b2b372b43264916481436164514251b3214321869054ba42a5b1a5918393629062b432a2b1849143919071546192869183b563b2637063b372936290628632763261326032)) = box12112_30_gram363_run0 := by decide +kernel

private def box12112_30_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram363_run0.bind (run row12112Orientation.signs 9 0x206464b342b3b463b263426343b2b372b432))).map Grid.toRows)
private def box12112_30_gram363_run32 : Option (Grid 12) := box12112_30_gram363_run32Rows.map Grid.ofRows
private theorem box12112_30_gram363_run32_eq : (box12112_30_gram363_run0.bind (run row12112Orientation.signs 9 0x206464b342b3b463b263426343b2b372b432)) = box12112_30_gram363_run32 := by decide +kernel

private theorem box12112_30_gram363_run : box12112_30_gram362_left.bind (run row12112Orientation.signs 41 0x206464b342b3b463b263426343b2b372b43264916481436164514251b3214321869054ba42a5b1a5918393629062b432a2b1849143919071546192869183b563b2637063b372936290628632763261326032) = box12112_30_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0x206464b342b3b463b263426343b2b372b43264916481436164514251b3214321869054ba42a5b1a5918393629062b432a2b1849143919071546192869183b563b2637063b372936290628632763261326032 box12112_30_gram363_run0_eq (box12112_30_gram363_run32_eq)

def box12112_30_gram363 : Tree 12 := .close 41 0x206464b342b3b463b263426343b2b372b43264916481436164514251b3214321869054ba42a5b1a5918393629062b432a2b1849143919071546192869183b563b2637063b372936290628632763261326032
private theorem box12112_30_gram363_checked : box12112_30_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram362_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram363_run (by decide +kernel)

private def box12112_30_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram362_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563b263a982b372a152b432b132a2b1439192715461a2514251b32154bab1a59183b563b263b37293626532b432b132a1326132a2b1a251b321))).map Grid.toRows)
private def box12112_30_gram364_run0 : Option (Grid 12) := box12112_30_gram364_run0Rows.map Grid.ofRows
private theorem box12112_30_gram364_run0_eq : (box12112_30_gram362_right.bind (run row12112Orientation.signs 32 0xb541b521b42154ba51ba42a5b1a4a194b563b263a982b372a152b432b132a2b1439192715461a2514251b32154bab1a59183b563b263b37293626532b432b132a1326132a2b1a251b321)) = box12112_30_gram364_run0 := by decide +kernel

private def box12112_30_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram364_run0.bind (run row12112Orientation.signs 5 0xb541b521b42154ba51ba))).map Grid.toRows)
private def box12112_30_gram364_run32 : Option (Grid 12) := box12112_30_gram364_run32Rows.map Grid.ofRows
private theorem box12112_30_gram364_run32_eq : (box12112_30_gram364_run0.bind (run row12112Orientation.signs 5 0xb541b521b42154ba51ba)) = box12112_30_gram364_run32 := by decide +kernel

private theorem box12112_30_gram364_run : box12112_30_gram362_right.bind (run row12112Orientation.signs 37 0xb541b521b42154ba51ba42a5b1a4a194b563b263a982b372a152b432b132a2b1439192715461a2514251b32154bab1a59183b563b263b37293626532b432b132a1326132a2b1a251b321) = box12112_30_gram364_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb541b521b42154ba51ba42a5b1a4a194b563b263a982b372a152b432b132a2b1439192715461a2514251b32154bab1a59183b563b263b37293626532b432b132a1326132a2b1a251b321 box12112_30_gram364_run0_eq (box12112_30_gram364_run32_eq)

def box12112_30_gram364 : Tree 12 := .close 37 0xb541b521b42154ba51ba42a5b1a4a194b563b263a982b372a152b432b132a2b1439192715461a2514251b32154bab1a59183b563b263b37293626532b432b132a1326132a2b1a251b321
private theorem box12112_30_gram364_checked : box12112_30_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram362_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram364_run (by decide +kernel)

def box12112_30_gram362 : Tree 12 := .split 86 0xa3b7a387b1a5b563b263b372b132a132a2b1a721b321a3b7a387b1a5b563b263b372b132a132a2b1a251a721b321a3b7b1a5b563b263b372a132b321a3b7a387b1a5b563b263b372b321b1a5b563b263b372b132a721b321b1a5b563b263b372a251b3214210b1a5b563b263b3724031b263b372b13243919183b263b372b263b372936292719183b2634253b37293627132927154617283b263b37286528152653281327132613251322130 3 6 (15942756206754) box12112_30_gram363 box12112_30_gram364
private theorem box12112_30_gram362_checked : box12112_30_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram361_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram362_run box12112_30_gram362_left_eq box12112_30_gram362_right_eq box12112_30_gram363_checked box12112_30_gram364_checked

private def box12112_30_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram361_right.bind (run row12112Orientation.signs 21 0x869186416198819691838692938293628491927192867283918371838673936286327632813261322130))).map Grid.toRows)
private def box12112_30_gram365_run0 : Option (Grid 12) := box12112_30_gram365_run0Rows.map Grid.ofRows
private theorem box12112_30_gram365_run0_eq : (box12112_30_gram361_right.bind (run row12112Orientation.signs 21 0x869186416198819691838692938293628491927192867283918371838673936286327632813261322130)) = box12112_30_gram365_run0 := by decide +kernel

private theorem box12112_30_gram365_run : box12112_30_gram361_right.bind (run row12112Orientation.signs 21 0x869186416198819691838692938293628491927192867283918371838673936286327632813261322130) = box12112_30_gram365_run0 :=
  box12112_30_gram365_run0_eq

def box12112_30_gram365 : Tree 12 := .close 21 0x869186416198819691838692938293628491927192867283918371838673936286327632813261322130
private theorem box12112_30_gram365_checked : box12112_30_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram365_run (by decide +kernel)

def box12112_30_gram361 : Tree 12 := .split 14 0x7285b2637521b38772857521a194728391837183b863815286328132 2 3 (59764143696730) box12112_30_gram362 box12112_30_gram365
private theorem box12112_30_gram361_checked : box12112_30_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram361_run box12112_30_gram361_left_eq box12112_30_gram361_right_eq box12112_30_gram362_checked box12112_30_gram365_checked

private theorem box12112_30_gram366_run : box12112_30_gram360_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram360_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram360_right

private def box12112_30_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram360_right 0 0 2 3 (59764143696730) false).map Grid.toRows)
private def box12112_30_gram366_left : Option (Grid 12) := box12112_30_gram366_leftRows.map Grid.ofRows
private theorem box12112_30_gram366_left_eq : splitChild? row12112Orientation.signs box12112_30_gram360_right 0 0 2 3 (59764143696730) false = box12112_30_gram366_left := by decide +kernel

private def box12112_30_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram360_right 0 0 2 3 (59764143696730) true).map Grid.toRows)
private def box12112_30_gram366_right : Option (Grid 12) := box12112_30_gram366_rightRows.map Grid.ofRows
private theorem box12112_30_gram366_right_eq : splitChild? row12112Orientation.signs box12112_30_gram360_right 0 0 2 3 (59764143696730) true = box12112_30_gram366_right := by decide +kernel

private def box12112_30_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram366_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b263538293622130))).map Grid.toRows)
private def box12112_30_gram367_run0 : Option (Grid 12) := box12112_30_gram367_run0Rows.map Grid.ofRows
private theorem box12112_30_gram367_run0_eq : (box12112_30_gram366_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b263538293622130)) = box12112_30_gram367_run0 := by decide +kernel

private theorem box12112_30_gram367_run : box12112_30_gram366_left.bind (run row12112Orientation.signs 19 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b263538293622130) = box12112_30_gram367_run0 :=
  box12112_30_gram367_run0_eq

def box12112_30_gram367 : Tree 12 := .close 19 0x21b7b1a5a1949183b563b263b37293626532813271325132927172839183b263538293622130
private theorem box12112_30_gram367_checked : box12112_30_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram367_run (by decide +kernel)

private def box12112_30_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram366_right.bind (run row12112Orientation.signs 32 0xa365a6b3b37272b1b321a321a3b7a2b7b1a5a194b563b263a982b372a3719271a251a721a1949183b263b3727132a25172839362653251327285a1949183b2635382813275212130))).map Grid.toRows)
private def box12112_30_gram368_run0 : Option (Grid 12) := box12112_30_gram368_run0Rows.map Grid.ofRows
private theorem box12112_30_gram368_run0_eq : (box12112_30_gram366_right.bind (run row12112Orientation.signs 32 0xa365a6b3b37272b1b321a321a3b7a2b7b1a5a194b563b263a982b372a3719271a251a721a1949183b263b3727132a25172839362653251327285a1949183b2635382813275212130)) = box12112_30_gram368_run0 := by decide +kernel

private def box12112_30_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram368_run0.bind (run row12112Orientation.signs 4 0xa365a6b3b37272b1))).map Grid.toRows)
private def box12112_30_gram368_run32 : Option (Grid 12) := box12112_30_gram368_run32Rows.map Grid.ofRows
private theorem box12112_30_gram368_run32_eq : (box12112_30_gram368_run0.bind (run row12112Orientation.signs 4 0xa365a6b3b37272b1)) = box12112_30_gram368_run32 := by decide +kernel

private theorem box12112_30_gram368_run : box12112_30_gram366_right.bind (run row12112Orientation.signs 36 0xa365a6b3b37272b1b321a321a3b7a2b7b1a5a194b563b263a982b372a3719271a251a721a1949183b263b3727132a25172839362653251327285a1949183b2635382813275212130) = box12112_30_gram368_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xa365a6b3b37272b1b321a321a3b7a2b7b1a5a194b563b263a982b372a3719271a251a721a1949183b263b3727132a25172839362653251327285a1949183b2635382813275212130 box12112_30_gram368_run0_eq (box12112_30_gram368_run32_eq)

def box12112_30_gram368 : Tree 12 := .close 36 0xa365a6b3b37272b1b321a321a3b7a2b7b1a5a194b563b263a982b372a3719271a251a721a1949183b263b3727132a25172839362653251327285a1949183b2635382813275212130
private theorem box12112_30_gram368_checked : box12112_30_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram368_run (by decide +kernel)

def box12112_30_gram366 : Tree 12 := .split 0 0x0 2 3 (59764143696730) box12112_30_gram367 box12112_30_gram368
private theorem box12112_30_gram366_checked : box12112_30_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram366_run box12112_30_gram366_left_eq box12112_30_gram366_right_eq box12112_30_gram367_checked box12112_30_gram368_checked

def box12112_30_gram360 : Tree 12 := .split 5 0x93629271918393629271 2 8 (-130922616308686) box12112_30_gram361 box12112_30_gram366
private theorem box12112_30_gram360_checked : box12112_30_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram360_run box12112_30_gram360_left_eq box12112_30_gram360_right_eq box12112_30_gram361_checked box12112_30_gram366_checked

def box12112_30_gram352 : Tree 12 := .split 9 0x7285752172857521b1657283813251322130 3 6 (10076956707081) box12112_30_gram353 box12112_30_gram360
private theorem box12112_30_gram352_checked : box12112_30_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram352_run box12112_30_gram352_left_eq box12112_30_gram352_right_eq box12112_30_gram353_checked box12112_30_gram360_checked

private def box12112_30_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram351_right.bind (run row12112Orientation.signs 8 0x92717521728372634253863281322130))).map Grid.toRows)
private def box12112_30_gram369_run0 : Option (Grid 12) := box12112_30_gram369_run0Rows.map Grid.ofRows
private theorem box12112_30_gram369_run0_eq : (box12112_30_gram351_right.bind (run row12112Orientation.signs 8 0x92717521728372634253863281322130)) = box12112_30_gram369_run0 := by decide +kernel

private theorem box12112_30_gram369_run : box12112_30_gram351_right.bind (run row12112Orientation.signs 8 0x92717521728372634253863281322130) = box12112_30_gram369_run0 :=
  box12112_30_gram369_run0_eq

private def box12112_30_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram369_run0 0 0 3 6 (10076956707081) false).map Grid.toRows)
private def box12112_30_gram369_left : Option (Grid 12) := box12112_30_gram369_leftRows.map Grid.ofRows
private theorem box12112_30_gram369_left_eq : splitChild? row12112Orientation.signs box12112_30_gram369_run0 0 0 3 6 (10076956707081) false = box12112_30_gram369_left := by decide +kernel

private def box12112_30_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram369_run0 0 0 3 6 (10076956707081) true).map Grid.toRows)
private def box12112_30_gram369_right : Option (Grid 12) := box12112_30_gram369_rightRows.map Grid.ofRows
private theorem box12112_30_gram369_right_eq : splitChild? row12112Orientation.signs box12112_30_gram369_run0 0 0 3 6 (10076956707081) true = box12112_30_gram369_right := by decide +kernel

private def box12112_30_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram369_left.bind (run row12112Orientation.signs 9 0x927191837063936276838673863261326032))).map Grid.toRows)
private def box12112_30_gram370_run0 : Option (Grid 12) := box12112_30_gram370_run0Rows.map Grid.ofRows
private theorem box12112_30_gram370_run0_eq : (box12112_30_gram369_left.bind (run row12112Orientation.signs 9 0x927191837063936276838673863261326032)) = box12112_30_gram370_run0 := by decide +kernel

private theorem box12112_30_gram370_run : box12112_30_gram369_left.bind (run row12112Orientation.signs 9 0x927191837063936276838673863261326032) = box12112_30_gram370_run0 :=
  box12112_30_gram370_run0_eq

private def box12112_30_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram370_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram370_left : Option (Grid 12) := box12112_30_gram370_leftRows.map Grid.ofRows
private theorem box12112_30_gram370_left_eq : splitChild? row12112Orientation.signs box12112_30_gram370_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram370_left := by decide +kernel

private def box12112_30_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram370_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram370_right : Option (Grid 12) := box12112_30_gram370_rightRows.map Grid.ofRows
private theorem box12112_30_gram370_right_eq : splitChild? row12112Orientation.signs box12112_30_gram370_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram370_right := by decide +kernel

private def box12112_30_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram370_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_30_gram371_run0 : Option (Grid 12) := box12112_30_gram371_run0Rows.map Grid.ofRows
private theorem box12112_30_gram371_run0_eq : (box12112_30_gram370_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_30_gram371_run0 := by decide +kernel

private theorem box12112_30_gram371_run : box12112_30_gram370_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_30_gram371_run0 :=
  box12112_30_gram371_run0_eq

def box12112_30_gram371 : Tree 12 := .close 2 0x82968632
private theorem box12112_30_gram371_checked : box12112_30_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram371_run (by decide +kernel)

private def box12112_30_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram370_right.bind (run row12112Orientation.signs 32 0x8641869084906198819690869183816380639382936284919271907186909183718381638063936290629286869090719031918393829362927192867285718381528132))).map Grid.toRows)
private def box12112_30_gram372_run0 : Option (Grid 12) := box12112_30_gram372_run0Rows.map Grid.ofRows
private theorem box12112_30_gram372_run0_eq : (box12112_30_gram370_right.bind (run row12112Orientation.signs 32 0x8641869084906198819690869183816380639382936284919271907186909183718381638063936290629286869090719031918393829362927192867285718381528132)) = box12112_30_gram372_run0 := by decide +kernel

private def box12112_30_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram372_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_30_gram372_run32 : Option (Grid 12) := box12112_30_gram372_run32Rows.map Grid.ofRows
private theorem box12112_30_gram372_run32_eq : (box12112_30_gram372_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_30_gram372_run32 := by decide +kernel

private theorem box12112_30_gram372_run : box12112_30_gram370_right.bind (run row12112Orientation.signs 34 0x8641869084906198819690869183816380639382936284919271907186909183718381638063936290629286869090719031918393829362927192867285718381528132) = box12112_30_gram372_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869084906198819690869183816380639382936284919271907186909183718381638063936290629286869090719031918393829362927192867285718381528132 box12112_30_gram372_run0_eq (box12112_30_gram372_run32_eq)

def box12112_30_gram372 : Tree 12 := .close 34 0x8641869084906198819690869183816380639382936284919271907186909183718381638063936290629286869090719031918393829362927192867285718381528132
private theorem box12112_30_gram372_checked : box12112_30_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram372_run (by decide +kernel)

def box12112_30_gram370 : Tree 12 := .split 9 0x927191837063936276838673863261326032 2 8 (-130922616308686) box12112_30_gram371 box12112_30_gram372
private theorem box12112_30_gram370_checked : box12112_30_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram369_left = true :=
  Tree.checkToFrom_split_eq box12112_30_gram370_run box12112_30_gram370_left_eq box12112_30_gram370_right_eq box12112_30_gram371_checked box12112_30_gram372_checked

private def box12112_30_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram369_right.bind (run row12112Orientation.signs 7 0x7063768386739362906261326032))).map Grid.toRows)
private def box12112_30_gram373_run0 : Option (Grid 12) := box12112_30_gram373_run0Rows.map Grid.ofRows
private theorem box12112_30_gram373_run0_eq : (box12112_30_gram369_right.bind (run row12112Orientation.signs 7 0x7063768386739362906261326032)) = box12112_30_gram373_run0 := by decide +kernel

private theorem box12112_30_gram373_run : box12112_30_gram369_right.bind (run row12112Orientation.signs 7 0x7063768386739362906261326032) = box12112_30_gram373_run0 :=
  box12112_30_gram373_run0_eq

private def box12112_30_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram373_run0 0 0 2 8 (-130922616308686) false).map Grid.toRows)
private def box12112_30_gram373_left : Option (Grid 12) := box12112_30_gram373_leftRows.map Grid.ofRows
private theorem box12112_30_gram373_left_eq : splitChild? row12112Orientation.signs box12112_30_gram373_run0 0 0 2 8 (-130922616308686) false = box12112_30_gram373_left := by decide +kernel

private def box12112_30_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram373_run0 0 0 2 8 (-130922616308686) true).map Grid.toRows)
private def box12112_30_gram373_right : Option (Grid 12) := box12112_30_gram373_rightRows.map Grid.ofRows
private theorem box12112_30_gram373_right_eq : splitChild? row12112Orientation.signs box12112_30_gram373_run0 0 0 2 8 (-130922616308686) true = box12112_30_gram373_right := by decide +kernel

private def box12112_30_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132))).map Grid.toRows)
private def box12112_30_gram374_run0 : Option (Grid 12) := box12112_30_gram374_run0Rows.map Grid.ofRows
private theorem box12112_30_gram374_run0_eq : (box12112_30_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132)) = box12112_30_gram374_run0 := by decide +kernel

private theorem box12112_30_gram374_run : box12112_30_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132) = box12112_30_gram374_run0 :=
  box12112_30_gram374_run0_eq

def box12112_30_gram374 : Tree 12 := .close 7 0x3198819691839382815286328132
private theorem box12112_30_gram374_checked : box12112_30_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram374_run (by decide +kernel)

private def box12112_30_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram373_right.bind (run row12112Orientation.signs 4 0x9071918371838152))).map Grid.toRows)
private def box12112_30_gram375_run0 : Option (Grid 12) := box12112_30_gram375_run0Rows.map Grid.ofRows
private theorem box12112_30_gram375_run0_eq : (box12112_30_gram373_right.bind (run row12112Orientation.signs 4 0x9071918371838152)) = box12112_30_gram375_run0 := by decide +kernel

private theorem box12112_30_gram375_run : box12112_30_gram373_right.bind (run row12112Orientation.signs 4 0x9071918371838152) = box12112_30_gram375_run0 :=
  box12112_30_gram375_run0_eq

private def box12112_30_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram375_run0 0 0 2 3 (71719252393982) false).map Grid.toRows)
private def box12112_30_gram375_left : Option (Grid 12) := box12112_30_gram375_leftRows.map Grid.ofRows
private theorem box12112_30_gram375_left_eq : splitChild? row12112Orientation.signs box12112_30_gram375_run0 0 0 2 3 (71719252393982) false = box12112_30_gram375_left := by decide +kernel

private def box12112_30_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram375_run0 0 0 2 3 (71719252393982) true).map Grid.toRows)
private def box12112_30_gram375_right : Option (Grid 12) := box12112_30_gram375_rightRows.map Grid.ofRows
private theorem box12112_30_gram375_right_eq : splitChild? row12112Orientation.signs box12112_30_gram375_run0 0 0 2 3 (71719252393982) true = box12112_30_gram375_right := by decide +kernel

private def box12112_30_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram375_left.bind (run row12112Orientation.signs 32 0x619464818690643081638453906290714031432186909286706376324391907190318690421072839183718370639362906281528052863276328132613251326032503292712130))).map Grid.toRows)
private def box12112_30_gram376_run0 : Option (Grid 12) := box12112_30_gram376_run0Rows.map Grid.ofRows
private theorem box12112_30_gram376_run0_eq : (box12112_30_gram375_left.bind (run row12112Orientation.signs 32 0x619464818690643081638453906290714031432186909286706376324391907190318690421072839183718370639362906281528052863276328132613251326032503292712130)) = box12112_30_gram376_run0 := by decide +kernel

private def box12112_30_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram376_run0.bind (run row12112Orientation.signs 4 0x6194648186906430))).map Grid.toRows)
private def box12112_30_gram376_run32 : Option (Grid 12) := box12112_30_gram376_run32Rows.map Grid.ofRows
private theorem box12112_30_gram376_run32_eq : (box12112_30_gram376_run0.bind (run row12112Orientation.signs 4 0x6194648186906430)) = box12112_30_gram376_run32 := by decide +kernel

private theorem box12112_30_gram376_run : box12112_30_gram375_left.bind (run row12112Orientation.signs 36 0x619464818690643081638453906290714031432186909286706376324391907190318690421072839183718370639362906281528052863276328132613251326032503292712130) = box12112_30_gram376_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x619464818690643081638453906290714031432186909286706376324391907190318690421072839183718370639362906281528052863276328132613251326032503292712130 box12112_30_gram376_run0_eq (box12112_30_gram376_run32_eq)

def box12112_30_gram376 : Tree 12 := .close 36 0x619464818690643081638453906290714031432186909286706376324391907190318690421072839183718370639362906281528052863276328132613251326032503292712130
private theorem box12112_30_gram376_checked : box12112_30_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram376_run (by decide +kernel)

private def box12112_30_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram375_right.bind (run row12112Orientation.signs 14 0x81968193918381639362927186909286906286328132613260322130))).map Grid.toRows)
private def box12112_30_gram377_run0 : Option (Grid 12) := box12112_30_gram377_run0Rows.map Grid.ofRows
private theorem box12112_30_gram377_run0_eq : (box12112_30_gram375_right.bind (run row12112Orientation.signs 14 0x81968193918381639362927186909286906286328132613260322130)) = box12112_30_gram377_run0 := by decide +kernel

private theorem box12112_30_gram377_run : box12112_30_gram375_right.bind (run row12112Orientation.signs 14 0x81968193918381639362927186909286906286328132613260322130) = box12112_30_gram377_run0 :=
  box12112_30_gram377_run0_eq

def box12112_30_gram377 : Tree 12 := .close 14 0x81968193918381639362927186909286906286328132613260322130
private theorem box12112_30_gram377_checked : box12112_30_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram377_run (by decide +kernel)

def box12112_30_gram375 : Tree 12 := .split 4 0x9071918371838152 2 3 (71719252393982) box12112_30_gram376 box12112_30_gram377
private theorem box12112_30_gram375_checked : box12112_30_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram375_run box12112_30_gram375_left_eq box12112_30_gram375_right_eq box12112_30_gram376_checked box12112_30_gram377_checked

def box12112_30_gram373 : Tree 12 := .split 7 0x7063768386739362906261326032 2 8 (-130922616308686) box12112_30_gram374 box12112_30_gram375
private theorem box12112_30_gram373_checked : box12112_30_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram369_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram373_run box12112_30_gram373_left_eq box12112_30_gram373_right_eq box12112_30_gram374_checked box12112_30_gram375_checked

def box12112_30_gram369 : Tree 12 := .split 8 0x92717521728372634253863281322130 3 6 (10076956707081) box12112_30_gram370 box12112_30_gram373
private theorem box12112_30_gram369_checked : box12112_30_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram369_run box12112_30_gram369_left_eq box12112_30_gram369_right_eq box12112_30_gram370_checked box12112_30_gram373_checked

def box12112_30_gram351 : Tree 12 := .split 0 0x0 2 3 (65741698045356) box12112_30_gram352 box12112_30_gram369
private theorem box12112_30_gram351_checked : box12112_30_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram349_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram351_run box12112_30_gram351_left_eq box12112_30_gram351_right_eq box12112_30_gram352_checked box12112_30_gram369_checked

def box12112_30_gram349 : Tree 12 := .split 7 0x5132867350635162653261326032 2 8 (-142149976792584) box12112_30_gram350 box12112_30_gram351
theorem box12112_30_gram349_checked : box12112_30_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram331_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram349_run box12112_30_gram349_left_eq box12112_30_gram349_right_eq box12112_30_gram350_checked box12112_30_gram351_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
