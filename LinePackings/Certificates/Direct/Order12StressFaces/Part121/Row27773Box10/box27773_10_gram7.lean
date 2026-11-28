module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box10.Bounds

/-! # Gram checks for row 27773 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram6_left.bind (run row27773Orientation.signs 2 0xa2655210))).map Grid.toRows)
private def box27773_10_gram7_run0 : Option (Grid 12) := box27773_10_gram7_run0Rows.map Grid.ofRows
private theorem box27773_10_gram7_run0_eq : (box27773_10_gram6_left.bind (run row27773Orientation.signs 2 0xa2655210)) = box27773_10_gram7_run0 := by decide +kernel

private theorem box27773_10_gram7_run : box27773_10_gram6_left.bind (run row27773Orientation.signs 2 0xa2655210) = box27773_10_gram7_run0 :=
  box27773_10_gram7_run0_eq

private def box27773_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram7_run0 0 0 0 5 (97075260746215) false).map Grid.toRows)
private def box27773_10_gram7_left : Option (Grid 12) := box27773_10_gram7_leftRows.map Grid.ofRows
private theorem box27773_10_gram7_left_eq : splitChild? row27773Orientation.signs box27773_10_gram7_run0 0 0 0 5 (97075260746215) false = box27773_10_gram7_left := by decide +kernel

private def box27773_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram7_run0 0 0 0 5 (97075260746215) true).map Grid.toRows)
private def box27773_10_gram7_right : Option (Grid 12) := box27773_10_gram7_rightRows.map Grid.ofRows
private theorem box27773_10_gram7_right_eq : splitChild? row27773Orientation.signs box27773_10_gram7_run0 0 0 0 5 (97075260746215) true = box27773_10_gram7_right := by decide +kernel

private def box27773_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram7_left.bind (run row27773Orientation.signs 32 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a6217321532150213250215095407520a2657564b2647354715461547054905364726372706263526152605276427532a28182714351425140517321532150214350325021505210))).map Grid.toRows)
private def box27773_10_gram8_run0 : Option (Grid 12) := box27773_10_gram8_run0Rows.map Grid.ofRows
private theorem box27773_10_gram8_run0_eq : (box27773_10_gram7_left.bind (run row27773Orientation.signs 32 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a6217321532150213250215095407520a2657564b2647354715461547054905364726372706263526152605276427532a28182714351425140517321532150214350325021505210)) = box27773_10_gram8_run0 := by decide +kernel

private def box27773_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram8_run0.bind (run row27773Orientation.signs 32 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a621732153215021))).map Grid.toRows)
private def box27773_10_gram8_run32 : Option (Grid 12) := box27773_10_gram8_run32Rows.map Grid.ofRows
private theorem box27773_10_gram8_run32_eq : (box27773_10_gram8_run0.bind (run row27773Orientation.signs 32 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a621732153215021)) = box27773_10_gram8_run32 := by decide +kernel

private def box27773_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram8_run32.bind (run row27773Orientation.signs 20 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251))).map Grid.toRows)
private def box27773_10_gram8_run64 : Option (Grid 12) := box27773_10_gram8_run64Rows.map Grid.ofRows
private theorem box27773_10_gram8_run64_eq : (box27773_10_gram8_run32.bind (run row27773Orientation.signs 20 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251)) = box27773_10_gram8_run64 := by decide +kernel

private theorem box27773_10_gram8_run : box27773_10_gram7_left.bind (run row27773Orientation.signs 84 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a6217321532150213250215095407520a2657564b2647354715461547054905364726372706263526152605276427532a28182714351425140517321532150214350325021505210) = box27773_10_gram8_run64 :=
  run_from_eq row27773Orientation.signs 32 52 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a6217321532150213250215095407520a2657564b2647354715461547054905364726372706263526152605276427532a28182714351425140517321532150214350325021505210 box27773_10_gram8_run0_eq (run_from_eq row27773Orientation.signs 32 20 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a621732153215021 box27773_10_gram8_run32_eq (box27773_10_gram8_run64_eq))

def box27773_10_gram8 : Tree 12 := .close 84 0x908798b697b6b786b8a586a5b864b764b564b5938463985386726472b7627632853282a182714251b4903250215096409540a2b6738686a5b2a5b465b3657154b59390538672647263726072b362b062763285328132a2818271425160514051a6217321532150213250215095407520a2657564b2647354715461547054905364726372706263526152605276427532a28182714351425140517321532150214350325021505210
private theorem box27773_10_gram8_checked : box27773_10_gram8.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram8_run (by decide +kernel)

private theorem box27773_10_gram9_run : box27773_10_gram7_right.bind (run row27773Orientation.signs 0 0x0) = box27773_10_gram7_right :=
  run_from_zero row27773Orientation.signs 0 box27773_10_gram7_right

private def box27773_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram7_right 0 0 1 2 (40591889804869) false).map Grid.toRows)
private def box27773_10_gram9_left : Option (Grid 12) := box27773_10_gram9_leftRows.map Grid.ofRows
private theorem box27773_10_gram9_left_eq : splitChild? row27773Orientation.signs box27773_10_gram7_right 0 0 1 2 (40591889804869) false = box27773_10_gram9_left := by decide +kernel

private def box27773_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram7_right 0 0 1 2 (40591889804869) true).map Grid.toRows)
private def box27773_10_gram9_right : Option (Grid 12) := box27773_10_gram9_rightRows.map Grid.ofRows
private theorem box27773_10_gram9_right_eq : splitChild? row27773Orientation.signs box27773_10_gram7_right 0 0 1 2 (40591889804869) true = box27773_10_gram9_right := by decide +kernel

private def box27773_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210))).map Grid.toRows)
private def box27773_10_gram10_run0 : Option (Grid 12) := box27773_10_gram10_run0Rows.map Grid.ofRows
private theorem box27773_10_gram10_run0_eq : (box27773_10_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210)) = box27773_10_gram10_run0 := by decide +kernel

private theorem box27773_10_gram10_run : box27773_10_gram9_left.bind (run row27773Orientation.signs 3 0x647242515210) = box27773_10_gram10_run0 :=
  box27773_10_gram10_run0_eq

def box27773_10_gram10 : Tree 12 := .close 3 0x647242515210
private theorem box27773_10_gram10_checked : box27773_10_gram10.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram10_run (by decide +kernel)

private def box27773_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram9_right.bind (run row27773Orientation.signs 6 0xa0216472a281827142513210))).map Grid.toRows)
private def box27773_10_gram11_run0 : Option (Grid 12) := box27773_10_gram11_run0Rows.map Grid.ofRows
private theorem box27773_10_gram11_run0_eq : (box27773_10_gram9_right.bind (run row27773Orientation.signs 6 0xa0216472a281827142513210)) = box27773_10_gram11_run0 := by decide +kernel

private theorem box27773_10_gram11_run : box27773_10_gram9_right.bind (run row27773Orientation.signs 6 0xa0216472a281827142513210) = box27773_10_gram11_run0 :=
  box27773_10_gram11_run0_eq

private def box27773_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram11_run0 0 0 0 5 (107650095001886) false).map Grid.toRows)
private def box27773_10_gram11_left : Option (Grid 12) := box27773_10_gram11_leftRows.map Grid.ofRows
private theorem box27773_10_gram11_left_eq : splitChild? row27773Orientation.signs box27773_10_gram11_run0 0 0 0 5 (107650095001886) false = box27773_10_gram11_left := by decide +kernel

private def box27773_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram11_run0 0 0 0 5 (107650095001886) true).map Grid.toRows)
private def box27773_10_gram11_right : Option (Grid 12) := box27773_10_gram11_rightRows.map Grid.ofRows
private theorem box27773_10_gram11_right_eq : splitChild? row27773Orientation.signs box27773_10_gram11_run0 0 0 0 5 (107650095001886) true = box27773_10_gram11_right := by decide +kernel

private def box27773_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram11_left.bind (run row27773Orientation.signs 32 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540a065b06471549053b492b0629540925390536072752170214350a6409540a475a265a065b2647154705490536472605275324251405175217321532132505210))).map Grid.toRows)
private def box27773_10_gram12_run0 : Option (Grid 12) := box27773_10_gram12_run0Rows.map Grid.ofRows
private theorem box27773_10_gram12_run0_eq : (box27773_10_gram11_left.bind (run row27773Orientation.signs 32 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540a065b06471549053b492b0629540925390536072752170214350a6409540a475a265a065b2647154705490536472605275324251405175217321532132505210)) = box27773_10_gram12_run0 := by decide +kernel

private def box27773_10_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram12_run0.bind (run row27773Orientation.signs 32 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540))).map Grid.toRows)
private def box27773_10_gram12_run32 : Option (Grid 12) := box27773_10_gram12_run32Rows.map Grid.ofRows
private theorem box27773_10_gram12_run32_eq : (box27773_10_gram12_run0.bind (run row27773Orientation.signs 32 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540)) = box27773_10_gram12_run32 := by decide +kernel

private def box27773_10_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram12_run32.bind (run row27773Orientation.signs 8 0x428784a582a5a295a9528532a2818271))).map Grid.toRows)
private def box27773_10_gram12_run64 : Option (Grid 12) := box27773_10_gram12_run64Rows.map Grid.ofRows
private theorem box27773_10_gram12_run64_eq : (box27773_10_gram12_run32.bind (run row27773Orientation.signs 8 0x428784a582a5a295a9528532a2818271)) = box27773_10_gram12_run64 := by decide +kernel

private theorem box27773_10_gram12_run : box27773_10_gram11_left.bind (run row27773Orientation.signs 72 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540a065b06471549053b492b0629540925390536072752170214350a6409540a475a265a065b2647154705490536472605275324251405175217321532132505210) = box27773_10_gram12_run64 :=
  run_from_eq row27773Orientation.signs 32 40 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540a065b06471549053b492b0629540925390536072752170214350a6409540a475a265a065b2647154705490536472605275324251405175217321532132505210 box27773_10_gram12_run0_eq (run_from_eq row27773Orientation.signs 32 8 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540 box27773_10_gram12_run32_eq (box27773_10_gram12_run64_eq))

def box27773_10_gram12 : Tree 12 := .close 72 0x428784a582a5a295a9528532a2818271a9b0a4b0b490b064715492539053b04360728132827185217521a0217021b4909540b340b06471549053607275328132a2818271752173217021b490a9509540a065b06471549053b492b0629540925390536072752170214350a6409540a475a265a065b2647154705490536472605275324251405175217321532132505210
private theorem box27773_10_gram12_checked : box27773_10_gram12.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram12_run (by decide +kernel)

private def box27773_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram11_right.bind (run row27773Orientation.signs 12 0xa4959540a065905395409053615095409053605240515310))).map Grid.toRows)
private def box27773_10_gram13_run0 : Option (Grid 12) := box27773_10_gram13_run0Rows.map Grid.ofRows
private theorem box27773_10_gram13_run0_eq : (box27773_10_gram11_right.bind (run row27773Orientation.signs 12 0xa4959540a065905395409053615095409053605240515310)) = box27773_10_gram13_run0 := by decide +kernel

private theorem box27773_10_gram13_run : box27773_10_gram11_right.bind (run row27773Orientation.signs 12 0xa4959540a065905395409053615095409053605240515310) = box27773_10_gram13_run0 :=
  box27773_10_gram13_run0_eq

private def box27773_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram13_run0 0 0 1 2 (48684975275178) false).map Grid.toRows)
private def box27773_10_gram13_left : Option (Grid 12) := box27773_10_gram13_leftRows.map Grid.ofRows
private theorem box27773_10_gram13_left_eq : splitChild? row27773Orientation.signs box27773_10_gram13_run0 0 0 1 2 (48684975275178) false = box27773_10_gram13_left := by decide +kernel

private def box27773_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_10_gram13_run0 0 0 1 2 (48684975275178) true).map Grid.toRows)
private def box27773_10_gram13_right : Option (Grid 12) := box27773_10_gram13_rightRows.map Grid.ofRows
private theorem box27773_10_gram13_right_eq : splitChild? row27773Orientation.signs box27773_10_gram13_run0 0 0 1 2 (48684975275178) true = box27773_10_gram13_right := by decide +kernel

private def box27773_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram13_left.bind (run row27773Orientation.signs 32 0xa182a152813282a1a2818271a2b6b2a57154b593b3628132a2818271a62175216350a2b67564b26471546154647263726072615270426042753281327032a28182714251a62173215321a640612052103210))).map Grid.toRows)
private def box27773_10_gram14_run0 : Option (Grid 12) := box27773_10_gram14_run0Rows.map Grid.ofRows
private theorem box27773_10_gram14_run0_eq : (box27773_10_gram13_left.bind (run row27773Orientation.signs 32 0xa182a152813282a1a2818271a2b6b2a57154b593b3628132a2818271a62175216350a2b67564b26471546154647263726072615270426042753281327032a28182714251a62173215321a640612052103210)) = box27773_10_gram14_run0 := by decide +kernel

private def box27773_10_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram14_run0.bind (run row27773Orientation.signs 9 0xa182a152813282a1a2818271a2b6b2a57154))).map Grid.toRows)
private def box27773_10_gram14_run32 : Option (Grid 12) := box27773_10_gram14_run32Rows.map Grid.ofRows
private theorem box27773_10_gram14_run32_eq : (box27773_10_gram14_run0.bind (run row27773Orientation.signs 9 0xa182a152813282a1a2818271a2b6b2a57154)) = box27773_10_gram14_run32 := by decide +kernel

private theorem box27773_10_gram14_run : box27773_10_gram13_left.bind (run row27773Orientation.signs 41 0xa182a152813282a1a2818271a2b6b2a57154b593b3628132a2818271a62175216350a2b67564b26471546154647263726072615270426042753281327032a28182714251a62173215321a640612052103210) = box27773_10_gram14_run32 :=
  run_from_eq row27773Orientation.signs 32 9 0xa182a152813282a1a2818271a2b6b2a57154b593b3628132a2818271a62175216350a2b67564b26471546154647263726072615270426042753281327032a28182714251a62173215321a640612052103210 box27773_10_gram14_run0_eq (box27773_10_gram14_run32_eq)

def box27773_10_gram14 : Tree 12 := .close 41 0xa182a152813282a1a2818271a2b6b2a57154b593b3628132a2818271a62175216350a2b67564b26471546154647263726072615270426042753281327032a28182714251a62173215321a640612052103210
private theorem box27773_10_gram14_checked : box27773_10_gram14.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram13_left = true :=
  Tree.checkToFrom_close_eq box27773_10_gram14_run (by decide +kernel)

private def box27773_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_10_gram13_right.bind (run row27773Orientation.signs 23 0xa1626152a2818271523032a8a265a352a1528132a2818271a621a321a26571547532a28173215321a64052103210))).map Grid.toRows)
private def box27773_10_gram15_run0 : Option (Grid 12) := box27773_10_gram15_run0Rows.map Grid.ofRows
private theorem box27773_10_gram15_run0_eq : (box27773_10_gram13_right.bind (run row27773Orientation.signs 23 0xa1626152a2818271523032a8a265a352a1528132a2818271a621a321a26571547532a28173215321a64052103210)) = box27773_10_gram15_run0 := by decide +kernel

private theorem box27773_10_gram15_run : box27773_10_gram13_right.bind (run row27773Orientation.signs 23 0xa1626152a2818271523032a8a265a352a1528132a2818271a621a321a26571547532a28173215321a64052103210) = box27773_10_gram15_run0 :=
  box27773_10_gram15_run0_eq

def box27773_10_gram15 : Tree 12 := .close 23 0xa1626152a2818271523032a8a265a352a1528132a2818271a621a321a26571547532a28173215321a64052103210
private theorem box27773_10_gram15_checked : box27773_10_gram15.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram13_right = true :=
  Tree.checkToFrom_close_eq box27773_10_gram15_run (by decide +kernel)

def box27773_10_gram13 : Tree 12 := .split 12 0xa4959540a065905395409053615095409053605240515310 1 2 (48684975275178) box27773_10_gram14 box27773_10_gram15
private theorem box27773_10_gram13_checked : box27773_10_gram13.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram11_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram13_run box27773_10_gram13_left_eq box27773_10_gram13_right_eq box27773_10_gram14_checked box27773_10_gram15_checked

def box27773_10_gram11 : Tree 12 := .split 6 0xa0216472a281827142513210 0 5 (107650095001886) box27773_10_gram12 box27773_10_gram13
private theorem box27773_10_gram11_checked : box27773_10_gram11.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram11_run box27773_10_gram11_left_eq box27773_10_gram11_right_eq box27773_10_gram12_checked box27773_10_gram13_checked

def box27773_10_gram9 : Tree 12 := .split 0 0x0 1 2 (40591889804869) box27773_10_gram10 box27773_10_gram11
private theorem box27773_10_gram9_checked : box27773_10_gram9.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27773_10_gram9_run box27773_10_gram9_left_eq box27773_10_gram9_right_eq box27773_10_gram10_checked box27773_10_gram11_checked

def box27773_10_gram7 : Tree 12 := .split 2 0xa2655210 0 5 (97075260746215) box27773_10_gram8 box27773_10_gram9
theorem box27773_10_gram7_checked : box27773_10_gram7.checkToFrom row27773Orientation.signs (fun _ => false) box27773_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27773_10_gram7_run box27773_10_gram7_left_eq box27773_10_gram7_right_eq box27773_10_gram8_checked box27773_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
