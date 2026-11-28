module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram933_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram839_right.bind (run row12112Orientation.signs 20 0x21304210321021303210728321303210213032102130321021303210613021303210603272302130))).map Grid.toRows)
private def box12112_23_gram933_run0 : Option (Grid 12) := box12112_23_gram933_run0Rows.map Grid.ofRows
private theorem box12112_23_gram933_run0_eq : (box12112_23_gram839_right.bind (run row12112Orientation.signs 20 0x21304210321021303210728321303210213032102130321021303210613021303210603272302130)) = box12112_23_gram933_run0 := by decide +kernel

private theorem box12112_23_gram933_run : box12112_23_gram839_right.bind (run row12112Orientation.signs 20 0x21304210321021303210728321303210213032102130321021303210613021303210603272302130) = box12112_23_gram933_run0 :=
  box12112_23_gram933_run0_eq

private def box12112_23_gram933_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram933_run0 0 0 3 6 (66186997918968) false).map Grid.toRows)
private def box12112_23_gram933_left : Option (Grid 12) := box12112_23_gram933_leftRows.map Grid.ofRows
private theorem box12112_23_gram933_left_eq : splitChild? row12112Orientation.signs box12112_23_gram933_run0 0 0 3 6 (66186997918968) false = box12112_23_gram933_left := by decide +kernel

private def box12112_23_gram933_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram933_run0 0 0 3 6 (66186997918968) true).map Grid.toRows)
private def box12112_23_gram933_right : Option (Grid 12) := box12112_23_gram933_rightRows.map Grid.ofRows
private theorem box12112_23_gram933_right_eq : splitChild? row12112Orientation.signs box12112_23_gram933_run0 0 0 3 6 (66186997918968) true = box12112_23_gram933_right := by decide +kernel

private def box12112_23_gram934_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram933_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032))).map Grid.toRows)
private def box12112_23_gram934_run0 : Option (Grid 12) := box12112_23_gram934_run0Rows.map Grid.ofRows
private theorem box12112_23_gram934_run0_eq : (box12112_23_gram933_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032)) = box12112_23_gram934_run0 := by decide +kernel

private theorem box12112_23_gram934_run : box12112_23_gram933_left.bind (run row12112Orientation.signs 6 0x425151325120506365326032) = box12112_23_gram934_run0 :=
  box12112_23_gram934_run0_eq

private def box12112_23_gram934_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram934_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram934_left : Option (Grid 12) := box12112_23_gram934_leftRows.map Grid.ofRows
private theorem box12112_23_gram934_left_eq : splitChild? row12112Orientation.signs box12112_23_gram934_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram934_left := by decide +kernel

private def box12112_23_gram934_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram934_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram934_right : Option (Grid 12) := box12112_23_gram934_rightRows.map Grid.ofRows
private theorem box12112_23_gram934_right_eq : splitChild? row12112Orientation.signs box12112_23_gram934_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram934_right := by decide +kernel

private def box12112_23_gram935_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram934_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_23_gram935_run0 : Option (Grid 12) := box12112_23_gram935_run0Rows.map Grid.ofRows
private theorem box12112_23_gram935_run0_eq : (box12112_23_gram934_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_23_gram935_run0 := by decide +kernel

private theorem box12112_23_gram935_run : box12112_23_gram934_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_23_gram935_run0 :=
  box12112_23_gram935_run0_eq

private def box12112_23_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram935_run0 0 0 3 6 (42514645235178) false).map Grid.toRows)
private def box12112_23_gram935_left : Option (Grid 12) := box12112_23_gram935_leftRows.map Grid.ofRows
private theorem box12112_23_gram935_left_eq : splitChild? row12112Orientation.signs box12112_23_gram935_run0 0 0 3 6 (42514645235178) false = box12112_23_gram935_left := by decide +kernel

private def box12112_23_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram935_run0 0 0 3 6 (42514645235178) true).map Grid.toRows)
private def box12112_23_gram935_right : Option (Grid 12) := box12112_23_gram935_rightRows.map Grid.ofRows
private theorem box12112_23_gram935_right_eq : splitChild? row12112Orientation.signs box12112_23_gram935_run0 0 0 3 6 (42514645235178) true = box12112_23_gram935_right := by decide +kernel

private theorem box12112_23_gram936_run : box12112_23_gram935_left.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram935_left :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram935_left

private def box12112_23_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram935_left 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram936_left : Option (Grid 12) := box12112_23_gram936_leftRows.map Grid.ofRows
private theorem box12112_23_gram936_left_eq : splitChild? row12112Orientation.signs box12112_23_gram935_left 0 0 2 8 (-94359057447180) false = box12112_23_gram936_left := by decide +kernel

private def box12112_23_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram935_left 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram936_right : Option (Grid 12) := box12112_23_gram936_rightRows.map Grid.ofRows
private theorem box12112_23_gram936_right_eq : splitChild? row12112Orientation.signs box12112_23_gram935_left 0 0 2 8 (-94359057447180) true = box12112_23_gram936_right := by decide +kernel

private def box12112_23_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram936_left.bind (run row12112Orientation.signs 4 0x9271728386328132))).map Grid.toRows)
private def box12112_23_gram937_run0 : Option (Grid 12) := box12112_23_gram937_run0Rows.map Grid.ofRows
private theorem box12112_23_gram937_run0_eq : (box12112_23_gram936_left.bind (run row12112Orientation.signs 4 0x9271728386328132)) = box12112_23_gram937_run0 := by decide +kernel

private theorem box12112_23_gram937_run : box12112_23_gram936_left.bind (run row12112Orientation.signs 4 0x9271728386328132) = box12112_23_gram937_run0 :=
  box12112_23_gram937_run0_eq

private def box12112_23_gram937_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram937_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram937_left : Option (Grid 12) := box12112_23_gram937_leftRows.map Grid.ofRows
private theorem box12112_23_gram937_left_eq : splitChild? row12112Orientation.signs box12112_23_gram937_run0 0 0 3 6 (30678468893283) false = box12112_23_gram937_left := by decide +kernel

private def box12112_23_gram937_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram937_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram937_right : Option (Grid 12) := box12112_23_gram937_rightRows.map Grid.ofRows
private theorem box12112_23_gram937_right_eq : splitChild? row12112Orientation.signs box12112_23_gram937_run0 0 0 3 6 (30678468893283) true = box12112_23_gram937_right := by decide +kernel

private def box12112_23_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram937_left.bind (run row12112Orientation.signs 9 0x927191838673706393629062863276326032))).map Grid.toRows)
private def box12112_23_gram938_run0 : Option (Grid 12) := box12112_23_gram938_run0Rows.map Grid.ofRows
private theorem box12112_23_gram938_run0_eq : (box12112_23_gram937_left.bind (run row12112Orientation.signs 9 0x927191838673706393629062863276326032)) = box12112_23_gram938_run0 := by decide +kernel

private theorem box12112_23_gram938_run : box12112_23_gram937_left.bind (run row12112Orientation.signs 9 0x927191838673706393629062863276326032) = box12112_23_gram938_run0 :=
  box12112_23_gram938_run0_eq

private def box12112_23_gram938_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram938_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram938_left : Option (Grid 12) := box12112_23_gram938_leftRows.map Grid.ofRows
private theorem box12112_23_gram938_left_eq : splitChild? row12112Orientation.signs box12112_23_gram938_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram938_left := by decide +kernel

private def box12112_23_gram938_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram938_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram938_right : Option (Grid 12) := box12112_23_gram938_rightRows.map Grid.ofRows
private theorem box12112_23_gram938_right_eq : splitChild? row12112Orientation.signs box12112_23_gram938_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram938_right := by decide +kernel

private def box12112_23_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram938_left.bind (run row12112Orientation.signs 5 0x98628632829692868632))).map Grid.toRows)
private def box12112_23_gram939_run0 : Option (Grid 12) := box12112_23_gram939_run0Rows.map Grid.ofRows
private theorem box12112_23_gram939_run0_eq : (box12112_23_gram938_left.bind (run row12112Orientation.signs 5 0x98628632829692868632)) = box12112_23_gram939_run0 := by decide +kernel

private theorem box12112_23_gram939_run : box12112_23_gram938_left.bind (run row12112Orientation.signs 5 0x98628632829692868632) = box12112_23_gram939_run0 :=
  box12112_23_gram939_run0_eq

def box12112_23_gram939 : Tree 12 := .close 5 0x98628632829692868632
private theorem box12112_23_gram939_checked : box12112_23_gram939.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram938_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram939_run (by decide +kernel)

private def box12112_23_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram938_right.bind (run row12112Orientation.signs 5 0x76838690907191838132))).map Grid.toRows)
private def box12112_23_gram940_run0 : Option (Grid 12) := box12112_23_gram940_run0Rows.map Grid.ofRows
private theorem box12112_23_gram940_run0_eq : (box12112_23_gram938_right.bind (run row12112Orientation.signs 5 0x76838690907191838132)) = box12112_23_gram940_run0 := by decide +kernel

private theorem box12112_23_gram940_run : box12112_23_gram938_right.bind (run row12112Orientation.signs 5 0x76838690907191838132) = box12112_23_gram940_run0 :=
  box12112_23_gram940_run0_eq

private def box12112_23_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram940_run0 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram940_left : Option (Grid 12) := box12112_23_gram940_leftRows.map Grid.ofRows
private theorem box12112_23_gram940_left_eq : splitChild? row12112Orientation.signs box12112_23_gram940_run0 0 0 2 3 (96573045673120) false = box12112_23_gram940_left := by decide +kernel

private def box12112_23_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram940_run0 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram940_right : Option (Grid 12) := box12112_23_gram940_rightRows.map Grid.ofRows
private theorem box12112_23_gram940_right_eq : splitChild? row12112Orientation.signs box12112_23_gram940_run0 0 0 2 3 (96573045673120) true = box12112_23_gram940_right := by decide +kernel

private def box12112_23_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram940_left.bind (run row12112Orientation.signs 32 0x91646483846384214321869064304230421081638063406384539071403143218690918371838163806370634391907142518690421076839183706393629062863281326132513260322130))).map Grid.toRows)
private def box12112_23_gram941_run0 : Option (Grid 12) := box12112_23_gram941_run0Rows.map Grid.ofRows
private theorem box12112_23_gram941_run0_eq : (box12112_23_gram940_left.bind (run row12112Orientation.signs 32 0x91646483846384214321869064304230421081638063406384539071403143218690918371838163806370634391907142518690421076839183706393629062863281326132513260322130)) = box12112_23_gram941_run0 := by decide +kernel

private def box12112_23_gram941_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram941_run0.bind (run row12112Orientation.signs 6 0x916464838463842143218690))).map Grid.toRows)
private def box12112_23_gram941_run32 : Option (Grid 12) := box12112_23_gram941_run32Rows.map Grid.ofRows
private theorem box12112_23_gram941_run32_eq : (box12112_23_gram941_run0.bind (run row12112Orientation.signs 6 0x916464838463842143218690)) = box12112_23_gram941_run32 := by decide +kernel

private theorem box12112_23_gram941_run : box12112_23_gram940_left.bind (run row12112Orientation.signs 38 0x91646483846384214321869064304230421081638063406384539071403143218690918371838163806370634391907142518690421076839183706393629062863281326132513260322130) = box12112_23_gram941_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x91646483846384214321869064304230421081638063406384539071403143218690918371838163806370634391907142518690421076839183706393629062863281326132513260322130 box12112_23_gram941_run0_eq (box12112_23_gram941_run32_eq)

def box12112_23_gram941 : Tree 12 := .close 38 0x91646483846384214321869064304230421081638063406384539071403143218690918371838163806370634391907142518690421076839183706393629062863281326132513260322130
private theorem box12112_23_gram941_checked : box12112_23_gram941.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram940_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram941_run (by decide +kernel)

private def box12112_23_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram940_right.bind (run row12112Orientation.signs 10 0x8096906290719286718370638632763281326032))).map Grid.toRows)
private def box12112_23_gram942_run0 : Option (Grid 12) := box12112_23_gram942_run0Rows.map Grid.ofRows
private theorem box12112_23_gram942_run0_eq : (box12112_23_gram940_right.bind (run row12112Orientation.signs 10 0x8096906290719286718370638632763281326032)) = box12112_23_gram942_run0 := by decide +kernel

private theorem box12112_23_gram942_run : box12112_23_gram940_right.bind (run row12112Orientation.signs 10 0x8096906290719286718370638632763281326032) = box12112_23_gram942_run0 :=
  box12112_23_gram942_run0_eq

def box12112_23_gram942 : Tree 12 := .close 10 0x8096906290719286718370638632763281326032
private theorem box12112_23_gram942_checked : box12112_23_gram942.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram940_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram942_run (by decide +kernel)

def box12112_23_gram940 : Tree 12 := .split 5 0x76838690907191838132 2 3 (96573045673120) box12112_23_gram941 box12112_23_gram942
private theorem box12112_23_gram940_checked : box12112_23_gram940.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram938_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram940_run box12112_23_gram940_left_eq box12112_23_gram940_right_eq box12112_23_gram941_checked box12112_23_gram942_checked

def box12112_23_gram938 : Tree 12 := .split 9 0x927191838673706393629062863276326032 2 8 (-105745263104633) box12112_23_gram939 box12112_23_gram940
private theorem box12112_23_gram938_checked : box12112_23_gram938.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram937_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram938_run box12112_23_gram938_left_eq box12112_23_gram938_right_eq box12112_23_gram939_checked box12112_23_gram940_checked

private def box12112_23_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram937_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032))).map Grid.toRows)
private def box12112_23_gram943_run0 : Option (Grid 12) := box12112_23_gram943_run0Rows.map Grid.ofRows
private theorem box12112_23_gram943_run0_eq : (box12112_23_gram937_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032)) = box12112_23_gram943_run0 := by decide +kernel

private theorem box12112_23_gram943_run : box12112_23_gram937_right.bind (run row12112Orientation.signs 10 0x8690907170637683918386739362906261326032) = box12112_23_gram943_run0 :=
  box12112_23_gram943_run0_eq

private def box12112_23_gram943_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram943_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram943_left : Option (Grid 12) := box12112_23_gram943_leftRows.map Grid.ofRows
private theorem box12112_23_gram943_left_eq : splitChild? row12112Orientation.signs box12112_23_gram943_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram943_left := by decide +kernel

private def box12112_23_gram943_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram943_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram943_right : Option (Grid 12) := box12112_23_gram943_rightRows.map Grid.ofRows
private theorem box12112_23_gram943_right_eq : splitChild? row12112Orientation.signs box12112_23_gram943_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram943_right := by decide +kernel

private def box12112_23_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram943_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132))).map Grid.toRows)
private def box12112_23_gram944_run0 : Option (Grid 12) := box12112_23_gram944_run0Rows.map Grid.ofRows
private theorem box12112_23_gram944_run0_eq : (box12112_23_gram943_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132)) = box12112_23_gram944_run0 := by decide +kernel

private theorem box12112_23_gram944_run : box12112_23_gram943_left.bind (run row12112Orientation.signs 10 0x8196819391838692936292719286728386328132) = box12112_23_gram944_run0 :=
  box12112_23_gram944_run0_eq

def box12112_23_gram944 : Tree 12 := .close 10 0x8196819391838692936292719286728386328132
private theorem box12112_23_gram944_checked : box12112_23_gram944.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram943_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram944_run (by decide +kernel)

private theorem box12112_23_gram945_run : box12112_23_gram943_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram943_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram943_right

private def box12112_23_gram945_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram943_right 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram945_left : Option (Grid 12) := box12112_23_gram945_leftRows.map Grid.ofRows
private theorem box12112_23_gram945_left_eq : splitChild? row12112Orientation.signs box12112_23_gram943_right 0 0 2 3 (96573045673120) false = box12112_23_gram945_left := by decide +kernel

private def box12112_23_gram945_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram943_right 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram945_right : Option (Grid 12) := box12112_23_gram945_rightRows.map Grid.ofRows
private theorem box12112_23_gram945_right_eq : splitChild? row12112Orientation.signs box12112_23_gram943_right 0 0 2 3 (96573045673120) true = box12112_23_gram945_right := by decide +kernel

private def box12112_23_gram946_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram945_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936292712130))).map Grid.toRows)
private def box12112_23_gram946_run0 : Option (Grid 12) := box12112_23_gram946_run0Rows.map Grid.ofRows
private theorem box12112_23_gram946_run0_eq : (box12112_23_gram945_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936292712130)) = box12112_23_gram946_run0 := by decide +kernel

private theorem box12112_23_gram946_run : box12112_23_gram945_left.bind (run row12112Orientation.signs 9 0x619464304031432143919183936292712130) = box12112_23_gram946_run0 :=
  box12112_23_gram946_run0_eq

def box12112_23_gram946 : Tree 12 := .close 9 0x619464304031432143919183936292712130
private theorem box12112_23_gram946_checked : box12112_23_gram946.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram945_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram946_run (by decide +kernel)

private def box12112_23_gram947_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram945_right.bind (run row12112Orientation.signs 32 0x819661948193918381639382936264328132613292714251432186902130421032109286728380639062863251326032439190714251403186902130431032109286918371837063936290628632763281325132603240212130))).map Grid.toRows)
private def box12112_23_gram947_run0 : Option (Grid 12) := box12112_23_gram947_run0Rows.map Grid.ofRows
private theorem box12112_23_gram947_run0_eq : (box12112_23_gram945_right.bind (run row12112Orientation.signs 32 0x819661948193918381639382936264328132613292714251432186902130421032109286728380639062863251326032439190714251403186902130431032109286918371837063936290628632763281325132603240212130)) = box12112_23_gram947_run0 := by decide +kernel

private def box12112_23_gram947_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram947_run0.bind (run row12112Orientation.signs 13 0x8196619481939183816393829362643281326132927142514321))).map Grid.toRows)
private def box12112_23_gram947_run32 : Option (Grid 12) := box12112_23_gram947_run32Rows.map Grid.ofRows
private theorem box12112_23_gram947_run32_eq : (box12112_23_gram947_run0.bind (run row12112Orientation.signs 13 0x8196619481939183816393829362643281326132927142514321)) = box12112_23_gram947_run32 := by decide +kernel

private theorem box12112_23_gram947_run : box12112_23_gram945_right.bind (run row12112Orientation.signs 45 0x819661948193918381639382936264328132613292714251432186902130421032109286728380639062863251326032439190714251403186902130431032109286918371837063936290628632763281325132603240212130) = box12112_23_gram947_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x819661948193918381639382936264328132613292714251432186902130421032109286728380639062863251326032439190714251403186902130431032109286918371837063936290628632763281325132603240212130 box12112_23_gram947_run0_eq (box12112_23_gram947_run32_eq)

def box12112_23_gram947 : Tree 12 := .close 45 0x819661948193918381639382936264328132613292714251432186902130421032109286728380639062863251326032439190714251403186902130431032109286918371837063936290628632763281325132603240212130
private theorem box12112_23_gram947_checked : box12112_23_gram947.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram945_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram947_run (by decide +kernel)

def box12112_23_gram945 : Tree 12 := .split 0 0x0 2 3 (96573045673120) box12112_23_gram946 box12112_23_gram947
private theorem box12112_23_gram945_checked : box12112_23_gram945.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram943_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram945_run box12112_23_gram945_left_eq box12112_23_gram945_right_eq box12112_23_gram946_checked box12112_23_gram947_checked

def box12112_23_gram943 : Tree 12 := .split 10 0x8690907170637683918386739362906261326032 2 8 (-105745263104633) box12112_23_gram944 box12112_23_gram945
private theorem box12112_23_gram943_checked : box12112_23_gram943.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram937_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram943_run box12112_23_gram943_left_eq box12112_23_gram943_right_eq box12112_23_gram944_checked box12112_23_gram945_checked

def box12112_23_gram937 : Tree 12 := .split 4 0x9271728386328132 3 6 (30678468893283) box12112_23_gram938 box12112_23_gram943
private theorem box12112_23_gram937_checked : box12112_23_gram937.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram936_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram937_run box12112_23_gram937_left_eq box12112_23_gram937_right_eq box12112_23_gram938_checked box12112_23_gram943_checked

private def box12112_23_gram948_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram936_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram948_run0 : Option (Grid 12) := box12112_23_gram948_run0Rows.map Grid.ofRows
private theorem box12112_23_gram948_run0_eq : (box12112_23_gram936_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram948_run0 := by decide +kernel

private theorem box12112_23_gram948_run : box12112_23_gram936_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram948_run0 :=
  box12112_23_gram948_run0_eq

private def box12112_23_gram948_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram948_run0 0 0 3 6 (30678468893283) false).map Grid.toRows)
private def box12112_23_gram948_left : Option (Grid 12) := box12112_23_gram948_leftRows.map Grid.ofRows
private theorem box12112_23_gram948_left_eq : splitChild? row12112Orientation.signs box12112_23_gram948_run0 0 0 3 6 (30678468893283) false = box12112_23_gram948_left := by decide +kernel

private def box12112_23_gram948_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram948_run0 0 0 3 6 (30678468893283) true).map Grid.toRows)
private def box12112_23_gram948_right : Option (Grid 12) := box12112_23_gram948_rightRows.map Grid.ofRows
private theorem box12112_23_gram948_right_eq : splitChild? row12112Orientation.signs box12112_23_gram948_run0 0 0 3 6 (30678468893283) true = box12112_23_gram948_right := by decide +kernel

private def box12112_23_gram949_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram948_left.bind (run row12112Orientation.signs 4 0x7063936292717683))).map Grid.toRows)
private def box12112_23_gram949_run0 : Option (Grid 12) := box12112_23_gram949_run0Rows.map Grid.ofRows
private theorem box12112_23_gram949_run0_eq : (box12112_23_gram948_left.bind (run row12112Orientation.signs 4 0x7063936292717683)) = box12112_23_gram949_run0 := by decide +kernel

private theorem box12112_23_gram949_run : box12112_23_gram948_left.bind (run row12112Orientation.signs 4 0x7063936292717683) = box12112_23_gram949_run0 :=
  box12112_23_gram949_run0_eq

private def box12112_23_gram949_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram949_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram949_left : Option (Grid 12) := box12112_23_gram949_leftRows.map Grid.ofRows
private theorem box12112_23_gram949_left_eq : splitChild? row12112Orientation.signs box12112_23_gram949_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram949_left := by decide +kernel

private def box12112_23_gram949_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram949_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram949_right : Option (Grid 12) := box12112_23_gram949_rightRows.map Grid.ofRows
private theorem box12112_23_gram949_right_eq : splitChild? row12112Orientation.signs box12112_23_gram949_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram949_right := by decide +kernel

private def box12112_23_gram950_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram949_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132))).map Grid.toRows)
private def box12112_23_gram950_run0 : Option (Grid 12) := box12112_23_gram950_run0Rows.map Grid.ofRows
private theorem box12112_23_gram950_run0_eq : (box12112_23_gram949_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132)) = box12112_23_gram950_run0 := by decide +kernel

private theorem box12112_23_gram950_run : box12112_23_gram949_left.bind (run row12112Orientation.signs 8 0x90719183936290629271728391838132) = box12112_23_gram950_run0 :=
  box12112_23_gram950_run0_eq

private def box12112_23_gram950_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram950_run0 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram950_left : Option (Grid 12) := box12112_23_gram950_leftRows.map Grid.ofRows
private theorem box12112_23_gram950_left_eq : splitChild? row12112Orientation.signs box12112_23_gram950_run0 0 0 2 3 (96573045673120) false = box12112_23_gram950_left := by decide +kernel

private def box12112_23_gram950_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram950_run0 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram950_right : Option (Grid 12) := box12112_23_gram950_rightRows.map Grid.ofRows
private theorem box12112_23_gram950_right_eq : splitChild? row12112Orientation.signs box12112_23_gram950_run0 0 0 2 3 (96573045673120) true = box12112_23_gram950_right := by decide +kernel

private def box12112_23_gram951_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram950_left.bind (run row12112Orientation.signs 19 0x1043408284624362845286326432428140818431432143104210865265328132803240212130))).map Grid.toRows)
private def box12112_23_gram951_run0 : Option (Grid 12) := box12112_23_gram951_run0Rows.map Grid.ofRows
private theorem box12112_23_gram951_run0_eq : (box12112_23_gram950_left.bind (run row12112Orientation.signs 19 0x1043408284624362845286326432428140818431432143104210865265328132803240212130)) = box12112_23_gram951_run0 := by decide +kernel

private theorem box12112_23_gram951_run : box12112_23_gram950_left.bind (run row12112Orientation.signs 19 0x1043408284624362845286326432428140818431432143104210865265328132803240212130) = box12112_23_gram951_run0 :=
  box12112_23_gram951_run0_eq

def box12112_23_gram951 : Tree 12 := .close 19 0x1043408284624362845286326432428140818431432143104210865265328132803240212130
private theorem box12112_23_gram951_checked : box12112_23_gram951.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram950_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram951_run (by decide +kernel)

private def box12112_23_gram952_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram950_right.bind (run row12112Orientation.signs 17 0x61946483845386326132432186905320431042103210508290628032603240212130))).map Grid.toRows)
private def box12112_23_gram952_run0 : Option (Grid 12) := box12112_23_gram952_run0Rows.map Grid.ofRows
private theorem box12112_23_gram952_run0_eq : (box12112_23_gram950_right.bind (run row12112Orientation.signs 17 0x61946483845386326132432186905320431042103210508290628032603240212130)) = box12112_23_gram952_run0 := by decide +kernel

private theorem box12112_23_gram952_run : box12112_23_gram950_right.bind (run row12112Orientation.signs 17 0x61946483845386326132432186905320431042103210508290628032603240212130) = box12112_23_gram952_run0 :=
  box12112_23_gram952_run0_eq

def box12112_23_gram952 : Tree 12 := .close 17 0x61946483845386326132432186905320431042103210508290628032603240212130
private theorem box12112_23_gram952_checked : box12112_23_gram952.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram950_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram952_run (by decide +kernel)

def box12112_23_gram950 : Tree 12 := .split 8 0x90719183936290629271728391838132 2 3 (96573045673120) box12112_23_gram951 box12112_23_gram952
private theorem box12112_23_gram950_checked : box12112_23_gram950.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram949_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram950_run box12112_23_gram950_left_eq box12112_23_gram950_right_eq box12112_23_gram951_checked box12112_23_gram952_checked

private def box12112_23_gram953_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram949_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132))).map Grid.toRows)
private def box12112_23_gram953_run0 : Option (Grid 12) := box12112_23_gram953_run0Rows.map Grid.ofRows
private theorem box12112_23_gram953_run0_eq : (box12112_23_gram949_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132)) = box12112_23_gram953_run0 := by decide +kernel

private theorem box12112_23_gram953_run : box12112_23_gram949_right.bind (run row12112Orientation.signs 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132) = box12112_23_gram953_run0 :=
  box12112_23_gram953_run0_eq

def box12112_23_gram953 : Tree 12 := .close 19 0x4362643242814251843143214310549665828632957175214021428572837183518286528132
private theorem box12112_23_gram953_checked : box12112_23_gram953.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram949_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram953_run (by decide +kernel)

def box12112_23_gram949 : Tree 12 := .split 4 0x7063936292717683 2 8 (-82972851789727) box12112_23_gram950 box12112_23_gram953
private theorem box12112_23_gram949_checked : box12112_23_gram949.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram948_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram949_run box12112_23_gram949_left_eq box12112_23_gram949_right_eq box12112_23_gram950_checked box12112_23_gram953_checked

private def box12112_23_gram954_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram948_right.bind (run row12112Orientation.signs 4 0x7063768391636132))).map Grid.toRows)
private def box12112_23_gram954_run0 : Option (Grid 12) := box12112_23_gram954_run0Rows.map Grid.ofRows
private theorem box12112_23_gram954_run0_eq : (box12112_23_gram948_right.bind (run row12112Orientation.signs 4 0x7063768391636132)) = box12112_23_gram954_run0 := by decide +kernel

private theorem box12112_23_gram954_run : box12112_23_gram948_right.bind (run row12112Orientation.signs 4 0x7063768391636132) = box12112_23_gram954_run0 :=
  box12112_23_gram954_run0_eq

private def box12112_23_gram954_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram954_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram954_left : Option (Grid 12) := box12112_23_gram954_leftRows.map Grid.ofRows
private theorem box12112_23_gram954_left_eq : splitChild? row12112Orientation.signs box12112_23_gram954_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram954_left := by decide +kernel

private def box12112_23_gram954_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram954_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram954_right : Option (Grid 12) := box12112_23_gram954_rightRows.map Grid.ofRows
private theorem box12112_23_gram954_right_eq : splitChild? row12112Orientation.signs box12112_23_gram954_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram954_right := by decide +kernel

private def box12112_23_gram955_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram954_left.bind (run row12112Orientation.signs 7 0x9071918393629062927172838132))).map Grid.toRows)
private def box12112_23_gram955_run0 : Option (Grid 12) := box12112_23_gram955_run0Rows.map Grid.ofRows
private theorem box12112_23_gram955_run0_eq : (box12112_23_gram954_left.bind (run row12112Orientation.signs 7 0x9071918393629062927172838132)) = box12112_23_gram955_run0 := by decide +kernel

private theorem box12112_23_gram955_run : box12112_23_gram954_left.bind (run row12112Orientation.signs 7 0x9071918393629062927172838132) = box12112_23_gram955_run0 :=
  box12112_23_gram955_run0_eq

private def box12112_23_gram955_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram955_run0 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram955_left : Option (Grid 12) := box12112_23_gram955_leftRows.map Grid.ofRows
private theorem box12112_23_gram955_left_eq : splitChild? row12112Orientation.signs box12112_23_gram955_run0 0 0 2 3 (96573045673120) false = box12112_23_gram955_left := by decide +kernel

private def box12112_23_gram955_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram955_run0 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram955_right : Option (Grid 12) := box12112_23_gram955_rightRows.map Grid.ofRows
private theorem box12112_23_gram955_right_eq : splitChild? row12112Orientation.signs box12112_23_gram955_run0 0 0 2 3 (96573045673120) true = box12112_23_gram955_right := by decide +kernel

private def box12112_23_gram956_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram955_left.bind (run row12112Orientation.signs 13 0x6043436264324281408184314321431042108132603240212130))).map Grid.toRows)
private def box12112_23_gram956_run0 : Option (Grid 12) := box12112_23_gram956_run0Rows.map Grid.ofRows
private theorem box12112_23_gram956_run0_eq : (box12112_23_gram955_left.bind (run row12112Orientation.signs 13 0x6043436264324281408184314321431042108132603240212130)) = box12112_23_gram956_run0 := by decide +kernel

private theorem box12112_23_gram956_run : box12112_23_gram955_left.bind (run row12112Orientation.signs 13 0x6043436264324281408184314321431042108132603240212130) = box12112_23_gram956_run0 :=
  box12112_23_gram956_run0_eq

def box12112_23_gram956 : Tree 12 := .close 13 0x6043436264324281408184314321431042108132603240212130
private theorem box12112_23_gram956_checked : box12112_23_gram956.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram955_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram956_run (by decide +kernel)

private def box12112_23_gram957_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram955_right.bind (run row12112Orientation.signs 16 0x6194648384535382863243218690532043103210508290628032603240212130))).map Grid.toRows)
private def box12112_23_gram957_run0 : Option (Grid 12) := box12112_23_gram957_run0Rows.map Grid.ofRows
private theorem box12112_23_gram957_run0_eq : (box12112_23_gram955_right.bind (run row12112Orientation.signs 16 0x6194648384535382863243218690532043103210508290628032603240212130)) = box12112_23_gram957_run0 := by decide +kernel

private theorem box12112_23_gram957_run : box12112_23_gram955_right.bind (run row12112Orientation.signs 16 0x6194648384535382863243218690532043103210508290628032603240212130) = box12112_23_gram957_run0 :=
  box12112_23_gram957_run0_eq

def box12112_23_gram957 : Tree 12 := .close 16 0x6194648384535382863243218690532043103210508290628032603240212130
private theorem box12112_23_gram957_checked : box12112_23_gram957.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram955_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram957_run (by decide +kernel)

def box12112_23_gram955 : Tree 12 := .split 7 0x9071918393629062927172838132 2 3 (96573045673120) box12112_23_gram956 box12112_23_gram957
private theorem box12112_23_gram955_checked : box12112_23_gram955.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram954_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram955_run box12112_23_gram955_left_eq box12112_23_gram955_right_eq box12112_23_gram956_checked box12112_23_gram957_checked

private def box12112_23_gram958_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram954_right.bind (run row12112Orientation.signs 18 0x418284628452428142518431432143105496958686326532862140214285518286528132))).map Grid.toRows)
private def box12112_23_gram958_run0 : Option (Grid 12) := box12112_23_gram958_run0Rows.map Grid.ofRows
private theorem box12112_23_gram958_run0_eq : (box12112_23_gram954_right.bind (run row12112Orientation.signs 18 0x418284628452428142518431432143105496958686326532862140214285518286528132)) = box12112_23_gram958_run0 := by decide +kernel

private theorem box12112_23_gram958_run : box12112_23_gram954_right.bind (run row12112Orientation.signs 18 0x418284628452428142518431432143105496958686326532862140214285518286528132) = box12112_23_gram958_run0 :=
  box12112_23_gram958_run0_eq

def box12112_23_gram958 : Tree 12 := .close 18 0x418284628452428142518431432143105496958686326532862140214285518286528132
private theorem box12112_23_gram958_checked : box12112_23_gram958.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram954_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram958_run (by decide +kernel)

def box12112_23_gram954 : Tree 12 := .split 4 0x7063768391636132 2 8 (-82972851789727) box12112_23_gram955 box12112_23_gram958
private theorem box12112_23_gram954_checked : box12112_23_gram954.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram948_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram954_run box12112_23_gram954_left_eq box12112_23_gram954_right_eq box12112_23_gram955_checked box12112_23_gram958_checked

def box12112_23_gram948 : Tree 12 := .split 1 0x4285 3 6 (30678468893283) box12112_23_gram949 box12112_23_gram954
private theorem box12112_23_gram948_checked : box12112_23_gram948.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram936_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram948_run box12112_23_gram948_left_eq box12112_23_gram948_right_eq box12112_23_gram949_checked box12112_23_gram954_checked

def box12112_23_gram936 : Tree 12 := .split 0 0x0 2 8 (-94359057447180) box12112_23_gram937 box12112_23_gram948
private theorem box12112_23_gram936_checked : box12112_23_gram936.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram935_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram936_run box12112_23_gram936_left_eq box12112_23_gram936_right_eq box12112_23_gram937_checked box12112_23_gram948_checked

private def box12112_23_gram959_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram935_right.bind (run row12112Orientation.signs 4 0x9163936292716132))).map Grid.toRows)
private def box12112_23_gram959_run0 : Option (Grid 12) := box12112_23_gram959_run0Rows.map Grid.ofRows
private theorem box12112_23_gram959_run0_eq : (box12112_23_gram935_right.bind (run row12112Orientation.signs 4 0x9163936292716132)) = box12112_23_gram959_run0 := by decide +kernel

private theorem box12112_23_gram959_run : box12112_23_gram935_right.bind (run row12112Orientation.signs 4 0x9163936292716132) = box12112_23_gram959_run0 :=
  box12112_23_gram959_run0_eq

private def box12112_23_gram959_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram959_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram959_left : Option (Grid 12) := box12112_23_gram959_leftRows.map Grid.ofRows
private theorem box12112_23_gram959_left_eq : splitChild? row12112Orientation.signs box12112_23_gram959_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram959_left := by decide +kernel

private def box12112_23_gram959_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram959_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram959_right : Option (Grid 12) := box12112_23_gram959_rightRows.map Grid.ofRows
private theorem box12112_23_gram959_right_eq : splitChild? row12112Orientation.signs box12112_23_gram959_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram959_right := by decide +kernel

private def box12112_23_gram960_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram959_left.bind (run row12112Orientation.signs 1 0x9271))).map Grid.toRows)
private def box12112_23_gram960_run0 : Option (Grid 12) := box12112_23_gram960_run0Rows.map Grid.ofRows
private theorem box12112_23_gram960_run0_eq : (box12112_23_gram959_left.bind (run row12112Orientation.signs 1 0x9271)) = box12112_23_gram960_run0 := by decide +kernel

private theorem box12112_23_gram960_run : box12112_23_gram959_left.bind (run row12112Orientation.signs 1 0x9271) = box12112_23_gram960_run0 :=
  box12112_23_gram960_run0_eq

private def box12112_23_gram960_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram960_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram960_left : Option (Grid 12) := box12112_23_gram960_leftRows.map Grid.ofRows
private theorem box12112_23_gram960_left_eq : splitChild? row12112Orientation.signs box12112_23_gram960_run0 0 0 3 6 (54350821577073) false = box12112_23_gram960_left := by decide +kernel

private def box12112_23_gram960_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram960_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram960_right : Option (Grid 12) := box12112_23_gram960_rightRows.map Grid.ofRows
private theorem box12112_23_gram960_right_eq : splitChild? row12112Orientation.signs box12112_23_gram960_run0 0 0 3 6 (54350821577073) true = box12112_23_gram960_right := by decide +kernel

private def box12112_23_gram961_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram960_left.bind (run row12112Orientation.signs 2 0x93626132))).map Grid.toRows)
private def box12112_23_gram961_run0 : Option (Grid 12) := box12112_23_gram961_run0Rows.map Grid.ofRows
private theorem box12112_23_gram961_run0_eq : (box12112_23_gram960_left.bind (run row12112Orientation.signs 2 0x93626132)) = box12112_23_gram961_run0 := by decide +kernel

private theorem box12112_23_gram961_run : box12112_23_gram960_left.bind (run row12112Orientation.signs 2 0x93626132) = box12112_23_gram961_run0 :=
  box12112_23_gram961_run0_eq

private def box12112_23_gram961_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram961_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram961_left : Option (Grid 12) := box12112_23_gram961_leftRows.map Grid.ofRows
private theorem box12112_23_gram961_left_eq : splitChild? row12112Orientation.signs box12112_23_gram961_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram961_left := by decide +kernel

private def box12112_23_gram961_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram961_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram961_right : Option (Grid 12) := box12112_23_gram961_rightRows.map Grid.ofRows
private theorem box12112_23_gram961_right_eq : splitChild? row12112Orientation.signs box12112_23_gram961_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram961_right := by decide +kernel

private def box12112_23_gram962_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram961_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132))).map Grid.toRows)
private def box12112_23_gram962_run0 : Option (Grid 12) := box12112_23_gram962_run0Rows.map Grid.ofRows
private theorem box12112_23_gram962_run0_eq : (box12112_23_gram961_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132)) = box12112_23_gram962_run0 := by decide +kernel

private theorem box12112_23_gram962_run : box12112_23_gram961_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191838132) = box12112_23_gram962_run0 :=
  box12112_23_gram962_run0_eq

def box12112_23_gram962 : Tree 12 := .close 7 0x6194643040314321439191838132
private theorem box12112_23_gram962_checked : box12112_23_gram962.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram961_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram962_run (by decide +kernel)

private def box12112_23_gram963_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram961_right.bind (run row12112Orientation.signs 2 0x91838132))).map Grid.toRows)
private def box12112_23_gram963_run0 : Option (Grid 12) := box12112_23_gram963_run0Rows.map Grid.ofRows
private theorem box12112_23_gram963_run0_eq : (box12112_23_gram961_right.bind (run row12112Orientation.signs 2 0x91838132)) = box12112_23_gram963_run0 := by decide +kernel

private theorem box12112_23_gram963_run : box12112_23_gram961_right.bind (run row12112Orientation.signs 2 0x91838132) = box12112_23_gram963_run0 :=
  box12112_23_gram963_run0_eq

private def box12112_23_gram963_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram963_run0 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram963_left : Option (Grid 12) := box12112_23_gram963_leftRows.map Grid.ofRows
private theorem box12112_23_gram963_left_eq : splitChild? row12112Orientation.signs box12112_23_gram963_run0 0 0 2 3 (96573045673120) false = box12112_23_gram963_left := by decide +kernel

private def box12112_23_gram963_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram963_run0 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram963_right : Option (Grid 12) := box12112_23_gram963_rightRows.map Grid.ofRows
private theorem box12112_23_gram963_right_eq : splitChild? row12112Orientation.signs box12112_23_gram963_run0 0 0 2 3 (96573045673120) true = box12112_23_gram963_right := by decide +kernel

private def box12112_23_gram964_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram963_left.bind (run row12112Orientation.signs 12 0x619464304031432143914251936291626132513292712130))).map Grid.toRows)
private def box12112_23_gram964_run0 : Option (Grid 12) := box12112_23_gram964_run0Rows.map Grid.ofRows
private theorem box12112_23_gram964_run0_eq : (box12112_23_gram963_left.bind (run row12112Orientation.signs 12 0x619464304031432143914251936291626132513292712130)) = box12112_23_gram964_run0 := by decide +kernel

private theorem box12112_23_gram964_run : box12112_23_gram963_left.bind (run row12112Orientation.signs 12 0x619464304031432143914251936291626132513292712130) = box12112_23_gram964_run0 :=
  box12112_23_gram964_run0_eq

def box12112_23_gram964 : Tree 12 := .close 12 0x619464304031432143914251936291626132513292712130
private theorem box12112_23_gram964_checked : box12112_23_gram964.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram963_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram964_run (by decide +kernel)

private def box12112_23_gram965_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram963_right.bind (run row12112Orientation.signs 17 0x91646430431040636132603240314321213042103210439191834253936281322130))).map Grid.toRows)
private def box12112_23_gram965_run0 : Option (Grid 12) := box12112_23_gram965_run0Rows.map Grid.ofRows
private theorem box12112_23_gram965_run0_eq : (box12112_23_gram963_right.bind (run row12112Orientation.signs 17 0x91646430431040636132603240314321213042103210439191834253936281322130)) = box12112_23_gram965_run0 := by decide +kernel

private theorem box12112_23_gram965_run : box12112_23_gram963_right.bind (run row12112Orientation.signs 17 0x91646430431040636132603240314321213042103210439191834253936281322130) = box12112_23_gram965_run0 :=
  box12112_23_gram965_run0_eq

def box12112_23_gram965 : Tree 12 := .close 17 0x91646430431040636132603240314321213042103210439191834253936281322130
private theorem box12112_23_gram965_checked : box12112_23_gram965.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram963_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram965_run (by decide +kernel)

def box12112_23_gram963 : Tree 12 := .split 2 0x91838132 2 3 (96573045673120) box12112_23_gram964 box12112_23_gram965
private theorem box12112_23_gram963_checked : box12112_23_gram963.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram961_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram963_run box12112_23_gram963_left_eq box12112_23_gram963_right_eq box12112_23_gram964_checked box12112_23_gram965_checked

def box12112_23_gram961 : Tree 12 := .split 2 0x93626132 2 8 (-105745263104633) box12112_23_gram962 box12112_23_gram963
private theorem box12112_23_gram961_checked : box12112_23_gram961.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram960_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram961_run box12112_23_gram961_left_eq box12112_23_gram961_right_eq box12112_23_gram962_checked box12112_23_gram963_checked

private def box12112_23_gram966_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram960_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032))).map Grid.toRows)
private def box12112_23_gram966_run0 : Option (Grid 12) := box12112_23_gram966_run0Rows.map Grid.ofRows
private theorem box12112_23_gram966_run0_eq : (box12112_23_gram960_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032)) = box12112_23_gram966_run0 := by decide +kernel

private theorem box12112_23_gram966_run : box12112_23_gram960_right.bind (run row12112Orientation.signs 8 0x42104031439193629271916261326032) = box12112_23_gram966_run0 :=
  box12112_23_gram966_run0_eq

private def box12112_23_gram966_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram966_run0 0 0 2 8 (-105745263104633) false).map Grid.toRows)
private def box12112_23_gram966_left : Option (Grid 12) := box12112_23_gram966_leftRows.map Grid.ofRows
private theorem box12112_23_gram966_left_eq : splitChild? row12112Orientation.signs box12112_23_gram966_run0 0 0 2 8 (-105745263104633) false = box12112_23_gram966_left := by decide +kernel

private def box12112_23_gram966_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram966_run0 0 0 2 8 (-105745263104633) true).map Grid.toRows)
private def box12112_23_gram966_right : Option (Grid 12) := box12112_23_gram966_rightRows.map Grid.ofRows
private theorem box12112_23_gram966_right_eq : splitChild? row12112Orientation.signs box12112_23_gram966_run0 0 0 2 8 (-105745263104633) true = box12112_23_gram966_right := by decide +kernel

private def box12112_23_gram967_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram966_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132))).map Grid.toRows)
private def box12112_23_gram967_run0 : Option (Grid 12) := box12112_23_gram967_run0Rows.map Grid.ofRows
private theorem box12112_23_gram967_run0_eq : (box12112_23_gram966_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132)) = box12112_23_gram967_run0 := by decide +kernel

private theorem box12112_23_gram967_run : box12112_23_gram966_left.bind (run row12112Orientation.signs 8 0x61946430406340314321439191838132) = box12112_23_gram967_run0 :=
  box12112_23_gram967_run0_eq

def box12112_23_gram967 : Tree 12 := .close 8 0x61946430406340314321439191838132
private theorem box12112_23_gram967_checked : box12112_23_gram967.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram966_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram967_run (by decide +kernel)

private theorem box12112_23_gram968_run : box12112_23_gram966_right.bind (run row12112Orientation.signs 0 0x0) = box12112_23_gram966_right :=
  run_from_zero row12112Orientation.signs 0 box12112_23_gram966_right

private def box12112_23_gram968_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram966_right 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram968_left : Option (Grid 12) := box12112_23_gram968_leftRows.map Grid.ofRows
private theorem box12112_23_gram968_left_eq : splitChild? row12112Orientation.signs box12112_23_gram966_right 0 0 2 3 (96573045673120) false = box12112_23_gram968_left := by decide +kernel

private def box12112_23_gram968_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram966_right 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram968_right : Option (Grid 12) := box12112_23_gram968_rightRows.map Grid.ofRows
private theorem box12112_23_gram968_right_eq : splitChild? row12112Orientation.signs box12112_23_gram966_right 0 0 2 3 (96573045673120) true = box12112_23_gram968_right := by decide +kernel

private def box12112_23_gram969_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram968_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132))).map Grid.toRows)
private def box12112_23_gram969_run0 : Option (Grid 12) := box12112_23_gram969_run0Rows.map Grid.ofRows
private theorem box12112_23_gram969_run0_eq : (box12112_23_gram968_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132)) = box12112_23_gram969_run0 := by decide +kernel

private theorem box12112_23_gram969_run : box12112_23_gram968_left.bind (run row12112Orientation.signs 7 0x6194643040314321439191626132) = box12112_23_gram969_run0 :=
  box12112_23_gram969_run0_eq

def box12112_23_gram969 : Tree 12 := .close 7 0x6194643040314321439191626132
private theorem box12112_23_gram969_checked : box12112_23_gram969.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram968_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram969_run (by decide +kernel)

private def box12112_23_gram970_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram968_right.bind (run row12112Orientation.signs 9 0x619464304031432160324391918342538132))).map Grid.toRows)
private def box12112_23_gram970_run0 : Option (Grid 12) := box12112_23_gram970_run0Rows.map Grid.ofRows
private theorem box12112_23_gram970_run0_eq : (box12112_23_gram968_right.bind (run row12112Orientation.signs 9 0x619464304031432160324391918342538132)) = box12112_23_gram970_run0 := by decide +kernel

private theorem box12112_23_gram970_run : box12112_23_gram968_right.bind (run row12112Orientation.signs 9 0x619464304031432160324391918342538132) = box12112_23_gram970_run0 :=
  box12112_23_gram970_run0_eq

def box12112_23_gram970 : Tree 12 := .close 9 0x619464304031432160324391918342538132
private theorem box12112_23_gram970_checked : box12112_23_gram970.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram968_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram970_run (by decide +kernel)

def box12112_23_gram968 : Tree 12 := .split 0 0x0 2 3 (96573045673120) box12112_23_gram969 box12112_23_gram970
private theorem box12112_23_gram968_checked : box12112_23_gram968.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram966_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram968_run box12112_23_gram968_left_eq box12112_23_gram968_right_eq box12112_23_gram969_checked box12112_23_gram970_checked

def box12112_23_gram966 : Tree 12 := .split 8 0x42104031439193629271916261326032 2 8 (-105745263104633) box12112_23_gram967 box12112_23_gram968
private theorem box12112_23_gram966_checked : box12112_23_gram966.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram960_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram966_run box12112_23_gram966_left_eq box12112_23_gram966_right_eq box12112_23_gram967_checked box12112_23_gram968_checked

def box12112_23_gram960 : Tree 12 := .split 1 0x9271 3 6 (54350821577073) box12112_23_gram961 box12112_23_gram966
private theorem box12112_23_gram960_checked : box12112_23_gram960.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram959_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram960_run box12112_23_gram960_left_eq box12112_23_gram960_right_eq box12112_23_gram961_checked box12112_23_gram966_checked

private def box12112_23_gram971_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram959_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_23_gram971_run0 : Option (Grid 12) := box12112_23_gram971_run0Rows.map Grid.ofRows
private theorem box12112_23_gram971_run0_eq : (box12112_23_gram959_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_23_gram971_run0 := by decide +kernel

private theorem box12112_23_gram971_run : box12112_23_gram959_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_23_gram971_run0 :=
  box12112_23_gram971_run0_eq

private def box12112_23_gram971_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram971_run0 0 0 3 6 (54350821577073) false).map Grid.toRows)
private def box12112_23_gram971_left : Option (Grid 12) := box12112_23_gram971_leftRows.map Grid.ofRows
private theorem box12112_23_gram971_left_eq : splitChild? row12112Orientation.signs box12112_23_gram971_run0 0 0 3 6 (54350821577073) false = box12112_23_gram971_left := by decide +kernel

private def box12112_23_gram971_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram971_run0 0 0 3 6 (54350821577073) true).map Grid.toRows)
private def box12112_23_gram971_right : Option (Grid 12) := box12112_23_gram971_rightRows.map Grid.ofRows
private theorem box12112_23_gram971_right_eq : splitChild? row12112Orientation.signs box12112_23_gram971_run0 0 0 3 6 (54350821577073) true = box12112_23_gram971_right := by decide +kernel

private def box12112_23_gram972_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram971_left.bind (run row12112Orientation.signs 5 0x728070637683b1636032))).map Grid.toRows)
private def box12112_23_gram972_run0 : Option (Grid 12) := box12112_23_gram972_run0Rows.map Grid.ofRows
private theorem box12112_23_gram972_run0_eq : (box12112_23_gram971_left.bind (run row12112Orientation.signs 5 0x728070637683b1636032)) = box12112_23_gram972_run0 := by decide +kernel

private theorem box12112_23_gram972_run : box12112_23_gram971_left.bind (run row12112Orientation.signs 5 0x728070637683b1636032) = box12112_23_gram972_run0 :=
  box12112_23_gram972_run0_eq

private def box12112_23_gram972_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram972_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram972_left : Option (Grid 12) := box12112_23_gram972_leftRows.map Grid.ofRows
private theorem box12112_23_gram972_left_eq : splitChild? row12112Orientation.signs box12112_23_gram972_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram972_left := by decide +kernel

private def box12112_23_gram972_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram972_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram972_right : Option (Grid 12) := box12112_23_gram972_rightRows.map Grid.ofRows
private theorem box12112_23_gram972_right_eq : splitChild? row12112Orientation.signs box12112_23_gram972_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram972_right := by decide +kernel

private def box12112_23_gram973_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram972_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37253869286b2636582b37286328673b263b37276327283b263))).map Grid.toRows)
private def box12112_23_gram973_run0 : Option (Grid 12) := box12112_23_gram973_run0Rows.map Grid.ofRows
private theorem box12112_23_gram973_run0_eq : (box12112_23_gram972_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37253869286b2636582b37286328673b263b37276327283b263)) = box12112_23_gram973_run0 := by decide +kernel

private theorem box12112_23_gram973_run : box12112_23_gram972_left.bind (run row12112Orientation.signs 16 0xb263b372b263b37253869286b2636582b37286328673b263b37276327283b263) = box12112_23_gram973_run0 :=
  box12112_23_gram973_run0_eq

private def box12112_23_gram973_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram973_run0 0 0 2 3 (96573045673120) false).map Grid.toRows)
private def box12112_23_gram973_left : Option (Grid 12) := box12112_23_gram973_leftRows.map Grid.ofRows
private theorem box12112_23_gram973_left_eq : splitChild? row12112Orientation.signs box12112_23_gram973_run0 0 0 2 3 (96573045673120) false = box12112_23_gram973_left := by decide +kernel

private def box12112_23_gram973_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram973_run0 0 0 2 3 (96573045673120) true).map Grid.toRows)
private def box12112_23_gram973_right : Option (Grid 12) := box12112_23_gram973_rightRows.map Grid.ofRows
private theorem box12112_23_gram973_right_eq : splitChild? row12112Orientation.signs box12112_23_gram973_run0 0 0 2 3 (96573045673120) true = box12112_23_gram973_right := by decide +kernel

private def box12112_23_gram974_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram973_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476837183b563658253825182b372b172916286326532813271326132513292712130))).map Grid.toRows)
private def box12112_23_gram974_run0 : Option (Grid 12) := box12112_23_gram974_run0Rows.map Grid.ofRows
private theorem box12112_23_gram974_run0_eq : (box12112_23_gram973_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476837183b563658253825182b372b172916286326532813271326132513292712130)) = box12112_23_gram974_run0 := by decide +kernel

private theorem box12112_23_gram974_run : box12112_23_gram973_left.bind (run row12112Orientation.signs 20 0x71b6b1a5a19476837183b563658253825182b372b172916286326532813271326132513292712130) = box12112_23_gram974_run0 :=
  box12112_23_gram974_run0_eq

def box12112_23_gram974 : Tree 12 := .close 20 0x71b6b1a5a19476837183b563658253825182b372b172916286326532813271326132513292712130
private theorem box12112_23_gram974_checked : box12112_23_gram974.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram973_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram974_run (by decide +kernel)

private def box12112_23_gram975_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram973_right.bind (run row12112Orientation.signs 12 0x619464838453538291626132432121304310321040212130))).map Grid.toRows)
private def box12112_23_gram975_run0 : Option (Grid 12) := box12112_23_gram975_run0Rows.map Grid.ofRows
private theorem box12112_23_gram975_run0_eq : (box12112_23_gram973_right.bind (run row12112Orientation.signs 12 0x619464838453538291626132432121304310321040212130)) = box12112_23_gram975_run0 := by decide +kernel

private theorem box12112_23_gram975_run : box12112_23_gram973_right.bind (run row12112Orientation.signs 12 0x619464838453538291626132432121304310321040212130) = box12112_23_gram975_run0 :=
  box12112_23_gram975_run0_eq

def box12112_23_gram975 : Tree 12 := .close 12 0x619464838453538291626132432121304310321040212130
private theorem box12112_23_gram975_checked : box12112_23_gram975.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram973_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram975_run (by decide +kernel)

def box12112_23_gram973 : Tree 12 := .split 16 0xb263b372b263b37253869286b2636582b37286328673b263b37276327283b263 2 3 (96573045673120) box12112_23_gram974 box12112_23_gram975
private theorem box12112_23_gram973_checked : box12112_23_gram973.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram972_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram973_run box12112_23_gram973_left_eq box12112_23_gram973_right_eq box12112_23_gram974_checked box12112_23_gram975_checked

private def box12112_23_gram976_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram972_right.bind (run row12112Orientation.signs 13 0x4281846184314321431081636182863286214021428586528132))).map Grid.toRows)
private def box12112_23_gram976_run0 : Option (Grid 12) := box12112_23_gram976_run0Rows.map Grid.ofRows
private theorem box12112_23_gram976_run0_eq : (box12112_23_gram972_right.bind (run row12112Orientation.signs 13 0x4281846184314321431081636182863286214021428586528132)) = box12112_23_gram976_run0 := by decide +kernel

private theorem box12112_23_gram976_run : box12112_23_gram972_right.bind (run row12112Orientation.signs 13 0x4281846184314321431081636182863286214021428586528132) = box12112_23_gram976_run0 :=
  box12112_23_gram976_run0_eq

def box12112_23_gram976 : Tree 12 := .close 13 0x4281846184314321431081636182863286214021428586528132
private theorem box12112_23_gram976_checked : box12112_23_gram976.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram972_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram976_run (by decide +kernel)

def box12112_23_gram972 : Tree 12 := .split 5 0x728070637683b1636032 2 8 (-82972851789727) box12112_23_gram973 box12112_23_gram976
private theorem box12112_23_gram972_checked : box12112_23_gram972.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram971_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram972_run box12112_23_gram972_left_eq box12112_23_gram972_right_eq box12112_23_gram973_checked box12112_23_gram976_checked

private def box12112_23_gram977_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram971_right.bind (run row12112Orientation.signs 11 0x43919362927172807263706391629271768365326132))).map Grid.toRows)
private def box12112_23_gram977_run0 : Option (Grid 12) := box12112_23_gram977_run0Rows.map Grid.ofRows
private theorem box12112_23_gram977_run0_eq : (box12112_23_gram971_right.bind (run row12112Orientation.signs 11 0x43919362927172807263706391629271768365326132)) = box12112_23_gram977_run0 := by decide +kernel

private theorem box12112_23_gram977_run : box12112_23_gram971_right.bind (run row12112Orientation.signs 11 0x43919362927172807263706391629271768365326132) = box12112_23_gram977_run0 :=
  box12112_23_gram977_run0_eq

private def box12112_23_gram977_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram977_run0 0 0 2 8 (-82972851789727) false).map Grid.toRows)
private def box12112_23_gram977_left : Option (Grid 12) := box12112_23_gram977_leftRows.map Grid.ofRows
private theorem box12112_23_gram977_left_eq : splitChild? row12112Orientation.signs box12112_23_gram977_run0 0 0 2 8 (-82972851789727) false = box12112_23_gram977_left := by decide +kernel

private def box12112_23_gram977_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram977_run0 0 0 2 8 (-82972851789727) true).map Grid.toRows)
private def box12112_23_gram977_right : Option (Grid 12) := box12112_23_gram977_rightRows.map Grid.ofRows
private theorem box12112_23_gram977_right_eq : splitChild? row12112Orientation.signs box12112_23_gram977_run0 0 0 2 8 (-82972851789727) true = box12112_23_gram977_right := by decide +kernel

private def box12112_23_gram978_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram977_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a152b4324321a2854391a8b5a194b863b5635382b37293629162927153869286b26365825182b3728632813286738173b263b372763271327283b263))).map Grid.toRows)
private def box12112_23_gram978_run0 : Option (Grid 12) := box12112_23_gram978_run0Rows.map Grid.ofRows
private theorem box12112_23_gram978_run0_eq : (box12112_23_gram977_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a152b4324321a2854391a8b5a194b863b5635382b37293629162927153869286b26365825182b3728632813286738173b263b372763271327283b263)) = box12112_23_gram978_run0 := by decide +kernel

private theorem box12112_23_gram978_run : box12112_23_gram977_left.bind (run row12112Orientation.signs 32 0x21b7b1a4a152b4324321a2854391a8b5a194b863b5635382b37293629162927153869286b26365825182b3728632813286738173b263b372763271327283b263) = box12112_23_gram978_run0 :=
  box12112_23_gram978_run0_eq

def box12112_23_gram978 : Tree 12 := .close 32 0x21b7b1a4a152b4324321a2854391a8b5a194b863b5635382b37293629162927153869286b26365825182b3728632813286738173b263b372763271327283b263
private theorem box12112_23_gram978_checked : box12112_23_gram978.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram977_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram978_run (by decide +kernel)

private def box12112_23_gram979_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram977_right.bind (run row12112Orientation.signs 10 0x8641843186214321428561838163618286528132))).map Grid.toRows)
private def box12112_23_gram979_run0 : Option (Grid 12) := box12112_23_gram979_run0Rows.map Grid.ofRows
private theorem box12112_23_gram979_run0_eq : (box12112_23_gram977_right.bind (run row12112Orientation.signs 10 0x8641843186214321428561838163618286528132)) = box12112_23_gram979_run0 := by decide +kernel

private theorem box12112_23_gram979_run : box12112_23_gram977_right.bind (run row12112Orientation.signs 10 0x8641843186214321428561838163618286528132) = box12112_23_gram979_run0 :=
  box12112_23_gram979_run0_eq

def box12112_23_gram979 : Tree 12 := .close 10 0x8641843186214321428561838163618286528132
private theorem box12112_23_gram979_checked : box12112_23_gram979.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram977_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram979_run (by decide +kernel)

def box12112_23_gram977 : Tree 12 := .split 11 0x43919362927172807263706391629271768365326132 2 8 (-82972851789727) box12112_23_gram978 box12112_23_gram979
private theorem box12112_23_gram977_checked : box12112_23_gram977.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram971_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram977_run box12112_23_gram977_left_eq box12112_23_gram977_right_eq box12112_23_gram978_checked box12112_23_gram979_checked

def box12112_23_gram971 : Tree 12 := .split 1 0x4285 3 6 (54350821577073) box12112_23_gram972 box12112_23_gram977
private theorem box12112_23_gram971_checked : box12112_23_gram971.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram959_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram971_run box12112_23_gram971_left_eq box12112_23_gram971_right_eq box12112_23_gram972_checked box12112_23_gram977_checked

def box12112_23_gram959 : Tree 12 := .split 4 0x9163936292716132 2 8 (-94359057447180) box12112_23_gram960 box12112_23_gram971
private theorem box12112_23_gram959_checked : box12112_23_gram959.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram935_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram959_run box12112_23_gram959_left_eq box12112_23_gram959_right_eq box12112_23_gram960_checked box12112_23_gram971_checked

def box12112_23_gram935 : Tree 12 := .split 1 0x7283 3 6 (42514645235178) box12112_23_gram936 box12112_23_gram959
private theorem box12112_23_gram935_checked : box12112_23_gram935.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram934_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram935_run box12112_23_gram935_left_eq box12112_23_gram935_right_eq box12112_23_gram936_checked box12112_23_gram959_checked

private def box12112_23_gram980_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram934_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132))).map Grid.toRows)
private def box12112_23_gram980_run0 : Option (Grid 12) := box12112_23_gram980_run0Rows.map Grid.ofRows
private theorem box12112_23_gram980_run0_eq : (box12112_23_gram934_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132)) = box12112_23_gram980_run0 := by decide +kernel

private theorem box12112_23_gram980_run : box12112_23_gram934_right.bind (run row12112Orientation.signs 9 0x432043854285842142858163618286528132) = box12112_23_gram980_run0 :=
  box12112_23_gram980_run0_eq

def box12112_23_gram980 : Tree 12 := .close 9 0x432043854285842142858163618286528132
private theorem box12112_23_gram980_checked : box12112_23_gram980.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram934_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram980_run (by decide +kernel)

def box12112_23_gram934 : Tree 12 := .split 6 0x425151325120506365326032 2 8 (-71586646132274) box12112_23_gram935 box12112_23_gram980
private theorem box12112_23_gram934_checked : box12112_23_gram934.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram933_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram934_run box12112_23_gram934_left_eq box12112_23_gram934_right_eq box12112_23_gram935_checked box12112_23_gram980_checked

private def box12112_23_gram981_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram933_right.bind (run row12112Orientation.signs 5 0x76838673763261326032))).map Grid.toRows)
private def box12112_23_gram981_run0 : Option (Grid 12) := box12112_23_gram981_run0Rows.map Grid.ofRows
private theorem box12112_23_gram981_run0_eq : (box12112_23_gram933_right.bind (run row12112Orientation.signs 5 0x76838673763261326032)) = box12112_23_gram981_run0 := by decide +kernel

private theorem box12112_23_gram981_run : box12112_23_gram933_right.bind (run row12112Orientation.signs 5 0x76838673763261326032) = box12112_23_gram981_run0 :=
  box12112_23_gram981_run0_eq

private def box12112_23_gram981_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram981_run0 0 0 2 8 (-71586646132274) false).map Grid.toRows)
private def box12112_23_gram981_left : Option (Grid 12) := box12112_23_gram981_leftRows.map Grid.ofRows
private theorem box12112_23_gram981_left_eq : splitChild? row12112Orientation.signs box12112_23_gram981_run0 0 0 2 8 (-71586646132274) false = box12112_23_gram981_left := by decide +kernel

private def box12112_23_gram981_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram981_run0 0 0 2 8 (-71586646132274) true).map Grid.toRows)
private def box12112_23_gram981_right : Option (Grid 12) := box12112_23_gram981_rightRows.map Grid.ofRows
private theorem box12112_23_gram981_right_eq : splitChild? row12112Orientation.signs box12112_23_gram981_run0 0 0 2 8 (-71586646132274) true = box12112_23_gram981_right := by decide +kernel

private def box12112_23_gram982_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram981_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582))).map Grid.toRows)
private def box12112_23_gram982_run0 : Option (Grid 12) := box12112_23_gram982_run0Rows.map Grid.ofRows
private theorem box12112_23_gram982_run0_eq : (box12112_23_gram981_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582)) = box12112_23_gram982_run0 := by decide +kernel

private theorem box12112_23_gram982_run : box12112_23_gram981_left.bind (run row12112Orientation.signs 7 0x4251513251626532927172836582) = box12112_23_gram982_run0 :=
  box12112_23_gram982_run0_eq

private def box12112_23_gram982_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram982_run0 0 0 3 6 (89859350602758) false).map Grid.toRows)
private def box12112_23_gram982_left : Option (Grid 12) := box12112_23_gram982_leftRows.map Grid.ofRows
private theorem box12112_23_gram982_left_eq : splitChild? row12112Orientation.signs box12112_23_gram982_run0 0 0 3 6 (89859350602758) false = box12112_23_gram982_left := by decide +kernel

private def box12112_23_gram982_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram982_run0 0 0 3 6 (89859350602758) true).map Grid.toRows)
private def box12112_23_gram982_right : Option (Grid 12) := box12112_23_gram982_rightRows.map Grid.ofRows
private theorem box12112_23_gram982_right_eq : splitChild? row12112Orientation.signs box12112_23_gram982_run0 0 0 3 6 (89859350602758) true = box12112_23_gram982_right := by decide +kernel

private def box12112_23_gram983_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram982_left.bind (run row12112Orientation.signs 17 0x4210439140319362916243919271726370639162b16076839163b063936261326032))).map Grid.toRows)
private def box12112_23_gram983_run0 : Option (Grid 12) := box12112_23_gram983_run0Rows.map Grid.ofRows
private theorem box12112_23_gram983_run0_eq : (box12112_23_gram982_left.bind (run row12112Orientation.signs 17 0x4210439140319362916243919271726370639162b16076839163b063936261326032)) = box12112_23_gram983_run0 := by decide +kernel

private theorem box12112_23_gram983_run : box12112_23_gram982_left.bind (run row12112Orientation.signs 17 0x4210439140319362916243919271726370639162b16076839163b063936261326032) = box12112_23_gram983_run0 :=
  box12112_23_gram983_run0_eq

private def box12112_23_gram983_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram983_run0 0 0 2 8 (-94359057447180) false).map Grid.toRows)
private def box12112_23_gram983_left : Option (Grid 12) := box12112_23_gram983_leftRows.map Grid.ofRows
private theorem box12112_23_gram983_left_eq : splitChild? row12112Orientation.signs box12112_23_gram983_run0 0 0 2 8 (-94359057447180) false = box12112_23_gram983_left := by decide +kernel

private def box12112_23_gram983_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram983_run0 0 0 2 8 (-94359057447180) true).map Grid.toRows)
private def box12112_23_gram983_right : Option (Grid 12) := box12112_23_gram983_rightRows.map Grid.ofRows
private theorem box12112_23_gram983_right_eq : splitChild? row12112Orientation.signs box12112_23_gram983_run0 0 0 2 8 (-94359057447180) true = box12112_23_gram983_right := by decide +kernel

private def box12112_23_gram984_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram983_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283))).map Grid.toRows)
private def box12112_23_gram984_run0 : Option (Grid 12) := box12112_23_gram984_run0Rows.map Grid.ofRows
private theorem box12112_23_gram984_run0_eq : (box12112_23_gram983_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283)) = box12112_23_gram984_run0 := by decide +kernel

private theorem box12112_23_gram984_run : box12112_23_gram983_left.bind (run row12112Orientation.signs 6 0x421040314391936292717283) = box12112_23_gram984_run0 :=
  box12112_23_gram984_run0_eq

private def box12112_23_gram984_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram984_run0 0 0 3 6 (78023174260863) false).map Grid.toRows)
private def box12112_23_gram984_left : Option (Grid 12) := box12112_23_gram984_leftRows.map Grid.ofRows
private theorem box12112_23_gram984_left_eq : splitChild? row12112Orientation.signs box12112_23_gram984_run0 0 0 3 6 (78023174260863) false = box12112_23_gram984_left := by decide +kernel

private def box12112_23_gram984_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram984_run0 0 0 3 6 (78023174260863) true).map Grid.toRows)
private def box12112_23_gram984_right : Option (Grid 12) := box12112_23_gram984_rightRows.map Grid.ofRows
private theorem box12112_23_gram984_right_eq : splitChild? row12112Orientation.signs box12112_23_gram984_run0 0 0 3 6 (78023174260863) true = box12112_23_gram984_right := by decide +kernel

private def box12112_23_gram985_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram984_left.bind (run row12112Orientation.signs 21 0x613063106194643242616031432164304230619442634031432164304230403143214391916261326032))).map Grid.toRows)
private def box12112_23_gram985_run0 : Option (Grid 12) := box12112_23_gram985_run0Rows.map Grid.ofRows
private theorem box12112_23_gram985_run0_eq : (box12112_23_gram984_left.bind (run row12112Orientation.signs 21 0x613063106194643242616031432164304230619442634031432164304230403143214391916261326032)) = box12112_23_gram985_run0 := by decide +kernel

private theorem box12112_23_gram985_run : box12112_23_gram984_left.bind (run row12112Orientation.signs 21 0x613063106194643242616031432164304230619442634031432164304230403143214391916261326032) = box12112_23_gram985_run0 :=
  box12112_23_gram985_run0_eq

def box12112_23_gram985 : Tree 12 := .close 21 0x613063106194643242616031432164304230619442634031432164304230403143214391916261326032
private theorem box12112_23_gram985_checked : box12112_23_gram985.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram984_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram985_run (by decide +kernel)

private def box12112_23_gram986_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram984_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a461944263b172a142b4324031432164304230403143214230b3877285403175214321b863b26372634391b387a1947683b863916261326032))).map Grid.toRows)
private def box12112_23_gram986_run0 : Option (Grid 12) := box12112_23_gram986_run0Rows.map Grid.ofRows
private theorem box12112_23_gram986_run0_eq : (box12112_23_gram984_right.bind (run row12112Orientation.signs 32 0xb172b142b432b2614261432164304230b1a461944263b172a142b4324031432164304230403143214230b3877285403175214321b863b26372634391b387a1947683b863916261326032)) = box12112_23_gram986_run0 := by decide +kernel

private def box12112_23_gram986_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram986_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b2614261))).map Grid.toRows)
private def box12112_23_gram986_run32 : Option (Grid 12) := box12112_23_gram986_run32Rows.map Grid.ofRows
private theorem box12112_23_gram986_run32_eq : (box12112_23_gram986_run0.bind (run row12112Orientation.signs 5 0xb172b142b432b2614261)) = box12112_23_gram986_run32 := by decide +kernel

private theorem box12112_23_gram986_run : box12112_23_gram984_right.bind (run row12112Orientation.signs 37 0xb172b142b432b2614261432164304230b1a461944263b172a142b4324031432164304230403143214230b3877285403175214321b863b26372634391b387a1947683b863916261326032) = box12112_23_gram986_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0xb172b142b432b2614261432164304230b1a461944263b172a142b4324031432164304230403143214230b3877285403175214321b863b26372634391b387a1947683b863916261326032 box12112_23_gram986_run0_eq (box12112_23_gram986_run32_eq)

def box12112_23_gram986 : Tree 12 := .close 37 0xb172b142b432b2614261432164304230b1a461944263b172a142b4324031432164304230403143214230b3877285403175214321b863b26372634391b387a1947683b863916261326032
private theorem box12112_23_gram986_checked : box12112_23_gram986.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram984_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram986_run (by decide +kernel)

def box12112_23_gram984 : Tree 12 := .split 6 0x421040314391936292717283 3 6 (78023174260863) box12112_23_gram985 box12112_23_gram986
private theorem box12112_23_gram984_checked : box12112_23_gram984.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram983_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram984_run box12112_23_gram984_left_eq box12112_23_gram984_right_eq box12112_23_gram985_checked box12112_23_gram986_checked

private def box12112_23_gram987_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram983_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426172314230b1a4a1946194916471834263b1728162a142b432403186214321643042306194b26340634031432164304230b38740314321b86042857280))).map Grid.toRows)
private def box12112_23_gram987_run0 : Option (Grid 12) := box12112_23_gram987_run0Rows.map Grid.ofRows
private theorem box12112_23_gram987_run0_eq : (box12112_23_gram983_right.bind (run row12112Orientation.signs 32 0xb172b142b432b261426172314230b1a4a1946194916471834263b1728162a142b432403186214321643042306194b26340634031432164304230b38740314321b86042857280)) = box12112_23_gram987_run0 := by decide +kernel

private def box12112_23_gram987_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram987_run0.bind (run row12112Orientation.signs 3 0xb172b142b432))).map Grid.toRows)
private def box12112_23_gram987_run32 : Option (Grid 12) := box12112_23_gram987_run32Rows.map Grid.ofRows
private theorem box12112_23_gram987_run32_eq : (box12112_23_gram987_run0.bind (run row12112Orientation.signs 3 0xb172b142b432)) = box12112_23_gram987_run32 := by decide +kernel

private theorem box12112_23_gram987_run : box12112_23_gram983_right.bind (run row12112Orientation.signs 35 0xb172b142b432b261426172314230b1a4a1946194916471834263b1728162a142b432403186214321643042306194b26340634031432164304230b38740314321b86042857280) = box12112_23_gram987_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0xb172b142b432b261426172314230b1a4a1946194916471834263b1728162a142b432403186214321643042306194b26340634031432164304230b38740314321b86042857280 box12112_23_gram987_run0_eq (box12112_23_gram987_run32_eq)

def box12112_23_gram987 : Tree 12 := .close 35 0xb172b142b432b261426172314230b1a4a1946194916471834263b1728162a142b432403186214321643042306194b26340634031432164304230b38740314321b86042857280
private theorem box12112_23_gram987_checked : box12112_23_gram987.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram983_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram987_run (by decide +kernel)

def box12112_23_gram983 : Tree 12 := .split 17 0x4210439140319362916243919271726370639162b16076839163b063936261326032 2 8 (-94359057447180) box12112_23_gram984 box12112_23_gram987
private theorem box12112_23_gram983_checked : box12112_23_gram983.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram982_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram983_run box12112_23_gram983_left_eq box12112_23_gram983_right_eq box12112_23_gram984_checked box12112_23_gram987_checked

private def box12112_23_gram988_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram982_right.bind (run row12112Orientation.signs 32 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b2634031432164304230b387b863403143214210b387b86343914031b387b863936243919271b387a194b8637263936291629271b120b3877683b8637263b063916261326032))).map Grid.toRows)
private def box12112_23_gram988_run0 : Option (Grid 12) := box12112_23_gram988_run0Rows.map Grid.ofRows
private theorem box12112_23_gram988_run0_eq : (box12112_23_gram982_right.bind (run row12112Orientation.signs 32 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b2634031432164304230b387b863403143214210b387b86343914031b387b863936243919271b387a194b8637263936291629271b120b3877683b8637263b063916261326032)) = box12112_23_gram988_run0 := by decide +kernel

private def box12112_23_gram988_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram988_run0.bind (run row12112Orientation.signs 32 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b26340314321))).map Grid.toRows)
private def box12112_23_gram988_run32 : Option (Grid 12) := box12112_23_gram988_run32Rows.map Grid.ofRows
private theorem box12112_23_gram988_run32_eq : (box12112_23_gram988_run0.bind (run row12112Orientation.signs 32 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b26340314321)) = box12112_23_gram988_run32 := by decide +kernel

private def box12112_23_gram988_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram988_run32.bind (run row12112Orientation.signs 6 0x61b771b2b142b432b2617621))).map Grid.toRows)
private def box12112_23_gram988_run64 : Option (Grid 12) := box12112_23_gram988_run64Rows.map Grid.ofRows
private theorem box12112_23_gram988_run64_eq : (box12112_23_gram988_run32.bind (run row12112Orientation.signs 6 0x61b771b2b142b432b2617621)) = box12112_23_gram988_run64 := by decide +kernel

private theorem box12112_23_gram988_run : box12112_23_gram982_right.bind (run row12112Orientation.signs 70 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b2634031432164304230b387b863403143214210b387b86343914031b387b863936243919271b387a194b8637263936291629271b120b3877683b8637263b063916261326032) = box12112_23_gram988_run64 :=
  run_from_eq row12112Orientation.signs 32 38 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b2634031432164304230b387b863403143214210b387b86343914031b387b863936243919271b387a194b8637263936291629271b120b3877683b8637263b063916261326032 box12112_23_gram988_run0_eq (run_from_eq row12112Orientation.signs 32 6 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b26340314321 box12112_23_gram988_run32_eq (box12112_23_gram988_run64_eq))

def box12112_23_gram988 : Tree 12 := .close 70 0x61b771b2b142b432b261762143214230b3874296b1a46194b873b172b342a1426432b2614031b421432142304296b1a46194b172a142b4326432403143214230b3874296b863b2634031432164304230b387b863403143214210b387b86343914031b387b863936243919271b387a194b8637263936291629271b120b3877683b8637263b063916261326032
private theorem box12112_23_gram988_checked : box12112_23_gram988.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram982_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram988_run (by decide +kernel)

def box12112_23_gram982 : Tree 12 := .split 7 0x4251513251626532927172836582 3 6 (89859350602758) box12112_23_gram983 box12112_23_gram988
private theorem box12112_23_gram982_checked : box12112_23_gram982.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram981_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram982_run box12112_23_gram982_left_eq box12112_23_gram982_right_eq box12112_23_gram983_checked box12112_23_gram988_checked

private def box12112_23_gram989_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram981_right.bind (run row12112Orientation.signs 5 0x10838163806286328132))).map Grid.toRows)
private def box12112_23_gram989_run0 : Option (Grid 12) := box12112_23_gram989_run0Rows.map Grid.ofRows
private theorem box12112_23_gram989_run0_eq : (box12112_23_gram981_right.bind (run row12112Orientation.signs 5 0x10838163806286328132)) = box12112_23_gram989_run0 := by decide +kernel

private theorem box12112_23_gram989_run : box12112_23_gram981_right.bind (run row12112Orientation.signs 5 0x10838163806286328132) = box12112_23_gram989_run0 :=
  box12112_23_gram989_run0_eq

def box12112_23_gram989 : Tree 12 := .close 5 0x10838163806286328132
private theorem box12112_23_gram989_checked : box12112_23_gram989.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram981_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram989_run (by decide +kernel)

def box12112_23_gram981 : Tree 12 := .split 5 0x76838673763261326032 2 8 (-71586646132274) box12112_23_gram982 box12112_23_gram989
private theorem box12112_23_gram981_checked : box12112_23_gram981.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram933_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram981_run box12112_23_gram981_left_eq box12112_23_gram981_right_eq box12112_23_gram982_checked box12112_23_gram989_checked

def box12112_23_gram933 : Tree 12 := .split 20 0x21304210321021303210728321303210213032102130321021303210613021303210603272302130 3 6 (66186997918968) box12112_23_gram934 box12112_23_gram981
theorem box12112_23_gram933_checked : box12112_23_gram933.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram839_right = true :=
  Tree.checkToFrom_split_eq box12112_23_gram933_run box12112_23_gram933_left_eq box12112_23_gram933_right_eq box12112_23_gram934_checked box12112_23_gram981_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
