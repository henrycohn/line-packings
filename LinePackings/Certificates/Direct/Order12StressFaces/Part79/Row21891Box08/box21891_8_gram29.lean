module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box08.Bounds

/-! # Gram checks for row 21891 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram11_right.bind (run row21891Orientation.signs 27 0xa0517532813271328032703253718271823173215021213032108132713282712130321021303210a341823121303210a14221303210))).map Grid.toRows)
private def box21891_8_gram29_run0 : Option (Grid 12) := box21891_8_gram29_run0Rows.map Grid.ofRows
private theorem box21891_8_gram29_run0_eq : (box21891_8_gram11_right.bind (run row21891Orientation.signs 27 0xa0517532813271328032703253718271823173215021213032108132713282712130321021303210a341823121303210a14221303210)) = box21891_8_gram29_run0 := by decide +kernel

private theorem box21891_8_gram29_run : box21891_8_gram11_right.bind (run row21891Orientation.signs 27 0xa0517532813271328032703253718271823173215021213032108132713282712130321021303210a341823121303210a14221303210) = box21891_8_gram29_run0 :=
  box21891_8_gram29_run0_eq

private def box21891_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram29_run0 0 0 2 4 (-85448375593677) false).map Grid.toRows)
private def box21891_8_gram29_left : Option (Grid 12) := box21891_8_gram29_leftRows.map Grid.ofRows
private theorem box21891_8_gram29_left_eq : splitChild? row21891Orientation.signs box21891_8_gram29_run0 0 0 2 4 (-85448375593677) false = box21891_8_gram29_left := by decide +kernel

private def box21891_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram29_run0 0 0 2 4 (-85448375593677) true).map Grid.toRows)
private def box21891_8_gram29_right : Option (Grid 12) := box21891_8_gram29_rightRows.map Grid.ofRows
private theorem box21891_8_gram29_right_eq : splitChild? row21891Orientation.signs box21891_8_gram29_run0 0 0 2 4 (-85448375593677) true = box21891_8_gram29_right := by decide +kernel

private def box21891_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram29_left.bind (run row21891Orientation.signs 11 0xa051403192109163637243727642a14261424321a240))).map Grid.toRows)
private def box21891_8_gram30_run0 : Option (Grid 12) := box21891_8_gram30_run0Rows.map Grid.ofRows
private theorem box21891_8_gram30_run0_eq : (box21891_8_gram29_left.bind (run row21891Orientation.signs 11 0xa051403192109163637243727642a14261424321a240)) = box21891_8_gram30_run0 := by decide +kernel

private theorem box21891_8_gram30_run : box21891_8_gram29_left.bind (run row21891Orientation.signs 11 0xa051403192109163637243727642a14261424321a240) = box21891_8_gram30_run0 :=
  box21891_8_gram30_run0_eq

private def box21891_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram30_run0 0 0 2 4 (-95984599126275) false).map Grid.toRows)
private def box21891_8_gram30_left : Option (Grid 12) := box21891_8_gram30_leftRows.map Grid.ofRows
private theorem box21891_8_gram30_left_eq : splitChild? row21891Orientation.signs box21891_8_gram30_run0 0 0 2 4 (-95984599126275) false = box21891_8_gram30_left := by decide +kernel

private def box21891_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram30_run0 0 0 2 4 (-95984599126275) true).map Grid.toRows)
private def box21891_8_gram30_right : Option (Grid 12) := box21891_8_gram30_rightRows.map Grid.ofRows
private theorem box21891_8_gram30_right_eq : splitChild? row21891Orientation.signs box21891_8_gram30_run0 0 0 2 4 (-95984599126275) true = box21891_8_gram30_right := by decide +kernel

private def box21891_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram30_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a9609760926091609210a6749163a753a2538672637243726172607297627642a342a1426142a0427042a732a3414031a3214321a240))).map Grid.toRows)
private def box21891_8_gram31_run0 : Option (Grid 12) := box21891_8_gram31_run0Rows.map Grid.ofRows
private theorem box21891_8_gram31_run0_eq : (box21891_8_gram30_left.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a9609760926091609210a6749163a753a2538672637243726172607297627642a342a1426142a0427042a732a3414031a3214321a240)) = box21891_8_gram31_run0 := by decide +kernel

private def box21891_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram31_run0.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871))).map Grid.toRows)
private def box21891_8_gram31_run32 : Option (Grid 12) := box21891_8_gram31_run32Rows.map Grid.ofRows
private theorem box21891_8_gram31_run32_eq : (box21891_8_gram31_run0.bind (run row21891Orientation.signs 32 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871)) = box21891_8_gram31_run32 := by decide +kernel

private def box21891_8_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram31_run32.bind (run row21891Orientation.signs 11 0x86bab6a9a9b8987186716190a960a8609760916098ba))).map Grid.toRows)
private def box21891_8_gram31_run64 : Option (Grid 12) := box21891_8_gram31_run64Rows.map Grid.ofRows
private theorem box21891_8_gram31_run64_eq : (box21891_8_gram31_run32.bind (run row21891Orientation.signs 11 0x86bab6a9a9b8987186716190a960a8609760916098ba)) = box21891_8_gram31_run64 := by decide +kernel

private theorem box21891_8_gram31_run : box21891_8_gram30_left.bind (run row21891Orientation.signs 75 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a9609760926091609210a6749163a753a2538672637243726172607297627642a342a1426142a0427042a732a3414031a3214321a240) = box21891_8_gram31_run64 :=
  run_from_eq row21891Orientation.signs 32 43 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a9609760926091609210a6749163a753a2538672637243726172607297627642a342a1426142a0427042a732a3414031a3214321a240 box21891_8_gram31_run0_eq (run_from_eq row21891Orientation.signs 32 11 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871 box21891_8_gram31_run32_eq (box21891_8_gram31_run64_eq))

def box21891_8_gram31 : Tree 12 := .close 75 0x86bab6a9a9b8987186716190a960a8609760916098baa8b971a4a674869391839083a73297819871a82198baa8b99163a253976298715371a8216190a9609760921098baa8b971a4a6749163a25397627042a7329871a0514031a821a3216190a9609760926091609210a6749163a753a2538672637243726172607297627642a342a1426142a0427042a732a3414031a3214321a240
private theorem box21891_8_gram31_checked : box21891_8_gram31.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram31_run (by decide +kernel)

private def box21891_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram30_right.bind (run row21891Orientation.signs 10 0xb6a9a9609460607297627642a342a04270425432))).map Grid.toRows)
private def box21891_8_gram32_run0 : Option (Grid 12) := box21891_8_gram32_run0Rows.map Grid.ofRows
private theorem box21891_8_gram32_run0_eq : (box21891_8_gram30_right.bind (run row21891Orientation.signs 10 0xb6a9a9609460607297627642a342a04270425432)) = box21891_8_gram32_run0 := by decide +kernel

private theorem box21891_8_gram32_run : box21891_8_gram30_right.bind (run row21891Orientation.signs 10 0xb6a9a9609460607297627642a342a04270425432) = box21891_8_gram32_run0 :=
  box21891_8_gram32_run0_eq

private def box21891_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram32_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21891_8_gram32_left : Option (Grid 12) := box21891_8_gram32_leftRows.map Grid.ofRows
private theorem box21891_8_gram32_left_eq : splitChild? row21891Orientation.signs box21891_8_gram32_run0 0 0 1 2 (92919088964973) false = box21891_8_gram32_left := by decide +kernel

private def box21891_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram32_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21891_8_gram32_right : Option (Grid 12) := box21891_8_gram32_rightRows.map Grid.ofRows
private theorem box21891_8_gram32_right_eq : splitChild? row21891Orientation.signs box21891_8_gram32_run0 0 0 1 2 (92919088964973) true = box21891_8_gram32_right := by decide +kernel

private def box21891_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram32_left.bind (run row21891Orientation.signs 32 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051a821a96097609460a674a754a354a1549163a753a253924363726172a3427342714261427042a73275328132a051a34182314031542173215321432150213210))).map Grid.toRows)
private def box21891_8_gram33_run0 : Option (Grid 12) := box21891_8_gram33_run0Rows.map Grid.ofRows
private theorem box21891_8_gram33_run0_eq : (box21891_8_gram32_left.bind (run row21891Orientation.signs 32 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051a821a96097609460a674a754a354a1549163a753a253924363726172a3427342714261427042a73275328132a051a34182314031542173215321432150213210)) = box21891_8_gram33_run0 := by decide +kernel

private def box21891_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram33_run0.bind (run row21891Orientation.signs 29 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051))).map Grid.toRows)
private def box21891_8_gram33_run32 : Option (Grid 12) := box21891_8_gram33_run32Rows.map Grid.ofRows
private theorem box21891_8_gram33_run32_eq : (box21891_8_gram33_run0.bind (run row21891Orientation.signs 29 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051)) = box21891_8_gram33_run32 := by decide +kernel

private theorem box21891_8_gram33_run : box21891_8_gram32_left.bind (run row21891Orientation.signs 61 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051a821a96097609460a674a754a354a1549163a753a253924363726172a3427342714261427042a73275328132a051a34182314031542173215321432150213210) = box21891_8_gram33_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051a821a96097609460a674a754a354a1549163a753a253924363726172a3427342714261427042a73275328132a051a34182314031542173215321432150213210 box21891_8_gram33_run0_eq (box21891_8_gram33_run32_eq)

def box21891_8_gram33 : Tree 12 := .close 61 0x21646193918398baa8b9a9b89871a821a94098baa8b990839781987182719761a821a94098baa8b971649163a25397626142813298718271a051a821a96097609460a674a754a354a1549163a753a253924363726172a3427342714261427042a73275328132a051a34182314031542173215321432150213210
private theorem box21891_8_gram33_checked : box21891_8_gram33.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram33_run (by decide +kernel)

private def box21891_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram32_right.bind (run row21891Orientation.signs 32 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a960976021303210b2a67385a674a753a253914361726072a342a142714261427042a73285327532813270328271a251a051a34182314031732153214321502121303210))).map Grid.toRows)
private def box21891_8_gram34_run0 : Option (Grid 12) := box21891_8_gram34_run0Rows.map Grid.ofRows
private theorem box21891_8_gram34_run0_eq : (box21891_8_gram32_right.bind (run row21891Orientation.signs 32 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a960976021303210b2a67385a674a753a253914361726072a342a142714261427042a73285327532813270328271a251a051a34182314031732153214321502121303210)) = box21891_8_gram34_run0 := by decide +kernel

private def box21891_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram34_run0.bind (run row21891Orientation.signs 32 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a9609760))).map Grid.toRows)
private def box21891_8_gram34_run32 : Option (Grid 12) := box21891_8_gram34_run32Rows.map Grid.ofRows
private theorem box21891_8_gram34_run32_eq : (box21891_8_gram34_run0.bind (run row21891Orientation.signs 32 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a9609760)) = box21891_8_gram34_run32 := by decide +kernel

private def box21891_8_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram34_run32.bind (run row21891Orientation.signs 14 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6))).map Grid.toRows)
private def box21891_8_gram34_run64 : Option (Grid 12) := box21891_8_gram34_run64Rows.map Grid.ofRows
private theorem box21891_8_gram34_run64_eq : (box21891_8_gram34_run32.bind (run row21891Orientation.signs 14 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6)) = box21891_8_gram34_run64 := by decide +kernel

private theorem box21891_8_gram34_run : box21891_8_gram32_right.bind (run row21891Orientation.signs 78 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a960976021303210b2a67385a674a753a253914361726072a342a142714261427042a73285327532813270328271a251a051a34182314031732153214321502121303210) = box21891_8_gram34_run64 :=
  run_from_eq row21891Orientation.signs 32 46 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a960976021303210b2a67385a674a753a253914361726072a342a142714261427042a73285327532813270328271a251a051a34182314031732153214321502121303210 box21891_8_gram34_run0_eq (run_from_eq row21891Orientation.signs 32 14 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a9609760 box21891_8_gram34_run32_eq (box21891_8_gram34_run64_eq))

def box21891_8_gram34 : Tree 12 := .close 78 0xb184b164849361939183b6a2b4a2b690b4908490946098baa8b9b2a6b0a6b186b086b4a5a674b693b193b583b283b0839163a253b3a286726372a732987182719761a051a34182314031a821542173215321432180215021a960976021303210b2a67385a674a753a253914361726072a342a142714261427042a73285327532813270328271a251a051a34182314031732153214321502121303210
private theorem box21891_8_gram34_checked : box21891_8_gram34.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram34_run (by decide +kernel)

def box21891_8_gram32 : Tree 12 := .split 10 0xb6a9a9609460607297627642a342a04270425432 1 2 (92919088964973) box21891_8_gram33 box21891_8_gram34
private theorem box21891_8_gram32_checked : box21891_8_gram32.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram32_run box21891_8_gram32_left_eq box21891_8_gram32_right_eq box21891_8_gram33_checked box21891_8_gram34_checked

def box21891_8_gram30 : Tree 12 := .split 11 0xa051403192109163637243727642a14261424321a240 2 4 (-95984599126275) box21891_8_gram31 box21891_8_gram32
private theorem box21891_8_gram30_checked : box21891_8_gram30.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram30_run box21891_8_gram30_left_eq box21891_8_gram30_right_eq box21891_8_gram31_checked box21891_8_gram32_checked

private def box21891_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram29_right.bind (run row21891Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21891_8_gram35_run0 : Option (Grid 12) := box21891_8_gram35_run0Rows.map Grid.ofRows
private theorem box21891_8_gram35_run0_eq : (box21891_8_gram29_right.bind (run row21891Orientation.signs 2 0x54314321)) = box21891_8_gram35_run0 := by decide +kernel

private theorem box21891_8_gram35_run : box21891_8_gram29_right.bind (run row21891Orientation.signs 2 0x54314321) = box21891_8_gram35_run0 :=
  box21891_8_gram35_run0_eq

private def box21891_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram35_run0 0 0 2 4 (-74912152061080) false).map Grid.toRows)
private def box21891_8_gram35_left : Option (Grid 12) := box21891_8_gram35_leftRows.map Grid.ofRows
private theorem box21891_8_gram35_left_eq : splitChild? row21891Orientation.signs box21891_8_gram35_run0 0 0 2 4 (-74912152061080) false = box21891_8_gram35_left := by decide +kernel

private def box21891_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram35_run0 0 0 2 4 (-74912152061080) true).map Grid.toRows)
private def box21891_8_gram35_right : Option (Grid 12) := box21891_8_gram35_rightRows.map Grid.ofRows
private theorem box21891_8_gram35_right_eq : splitChild? row21891Orientation.signs box21891_8_gram35_run0 0 0 2 4 (-74912152061080) true = box21891_8_gram35_right := by decide +kernel

private def box21891_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram35_left.bind (run row21891Orientation.signs 10 0xb6a9a960946060727642a142a042704240515421))).map Grid.toRows)
private def box21891_8_gram36_run0 : Option (Grid 12) := box21891_8_gram36_run0Rows.map Grid.ofRows
private theorem box21891_8_gram36_run0_eq : (box21891_8_gram35_left.bind (run row21891Orientation.signs 10 0xb6a9a960946060727642a142a042704240515421)) = box21891_8_gram36_run0 := by decide +kernel

private theorem box21891_8_gram36_run : box21891_8_gram35_left.bind (run row21891Orientation.signs 10 0xb6a9a960946060727642a142a042704240515421) = box21891_8_gram36_run0 :=
  box21891_8_gram36_run0_eq

private def box21891_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram36_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21891_8_gram36_left : Option (Grid 12) := box21891_8_gram36_leftRows.map Grid.ofRows
private theorem box21891_8_gram36_left_eq : splitChild? row21891Orientation.signs box21891_8_gram36_run0 0 0 1 2 (92919088964973) false = box21891_8_gram36_left := by decide +kernel

private def box21891_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram36_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21891_8_gram36_right : Option (Grid 12) := box21891_8_gram36_rightRows.map Grid.ofRows
private theorem box21891_8_gram36_right_eq : splitChild? row21891Orientation.signs box21891_8_gram36_run0 0 0 1 2 (92919088964973) true = box21891_8_gram36_right := by decide +kernel

private def box21891_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram36_left.bind (run row21891Orientation.signs 32 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821a940924098baa25392439143976281328271a051a8219460a9409240a354a154a054a253924390436072a342714270424051a341823154215321432150213210))).map Grid.toRows)
private def box21891_8_gram37_run0 : Option (Grid 12) := box21891_8_gram37_run0Rows.map Grid.ofRows
private theorem box21891_8_gram37_run0_eq : (box21891_8_gram36_left.bind (run row21891Orientation.signs 32 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821a940924098baa25392439143976281328271a051a8219460a9409240a354a154a054a253924390436072a342714270424051a341823154215321432150213210)) = box21891_8_gram37_run0 := by decide +kernel

private def box21891_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram37_run0.bind (run row21891Orientation.signs 13 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821))).map Grid.toRows)
private def box21891_8_gram37_run32 : Option (Grid 12) := box21891_8_gram37_run32Rows.map Grid.ofRows
private theorem box21891_8_gram37_run32_eq : (box21891_8_gram37_run0.bind (run row21891Orientation.signs 13 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821)) = box21891_8_gram37_run32 := by decide +kernel

private theorem box21891_8_gram37_run : box21891_8_gram36_left.bind (run row21891Orientation.signs 45 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821a940924098baa25392439143976281328271a051a8219460a9409240a354a154a054a253924390436072a342714270424051a341823154215321432150213210) = box21891_8_gram37_run32 :=
  run_from_eq row21891Orientation.signs 32 13 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821a940924098baa25392439143976281328271a051a8219460a9409240a354a154a054a253924390436072a342714270424051a341823154215321432150213210 box21891_8_gram37_run0_eq (box21891_8_gram37_run32_eq)

def box21891_8_gram37 : Tree 12 := .close 45 0xa283a253a382a352a281a8b9a9b8987198baa8b997629871a821a940924098baa25392439143976281328271a051a8219460a9409240a354a154a054a253924390436072a342714270424051a341823154215321432150213210
private theorem box21891_8_gram37_checked : box21891_8_gram37.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram37_run (by decide +kernel)

private def box21891_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram36_right.bind (run row21891Orientation.signs 32 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a26572607265428532753281327032a0514051a3418231542173215321432121303210b296a154b283a2539243a342a1428271a341542153214321502121303210))).map Grid.toRows)
private def box21891_8_gram38_run0 : Option (Grid 12) := box21891_8_gram38_run0Rows.map Grid.ofRows
private theorem box21891_8_gram38_run0_eq : (box21891_8_gram36_right.bind (run row21891Orientation.signs 32 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a26572607265428532753281327032a0514051a3418231542173215321432121303210b296a154b283a2539243a342a1428271a341542153214321502121303210)) = box21891_8_gram38_run0 := by decide +kernel

private def box21891_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram38_run0.bind (run row21891Orientation.signs 22 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a2))).map Grid.toRows)
private def box21891_8_gram38_run32 : Option (Grid 12) := box21891_8_gram38_run32Rows.map Grid.ofRows
private theorem box21891_8_gram38_run32_eq : (box21891_8_gram38_run0.bind (run row21891Orientation.signs 22 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a2)) = box21891_8_gram38_run32 := by decide +kernel

private theorem box21891_8_gram38_run : box21891_8_gram36_right.bind (run row21891Orientation.signs 54 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a26572607265428532753281327032a0514051a3418231542173215321432121303210b296a154b283a2539243a342a1428271a341542153214321502121303210) = box21891_8_gram38_run32 :=
  run_from_eq row21891Orientation.signs 32 22 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a26572607265428532753281327032a0514051a3418231542173215321432121303210b296a154b283a2539243a342a1428271a341542153214321502121303210 box21891_8_gram38_run0_eq (box21891_8_gram38_run32_eq)

def box21891_8_gram38 : Tree 12 := .close 54 0xb096b08686b5b685b5a4b0a4b054b5838672853282718521b4a0b690b4909460b4a5b3a5b065b583b083b3a26572607265428532753281327032a0514051a3418231542173215321432121303210b296a154b283a2539243a342a1428271a341542153214321502121303210
private theorem box21891_8_gram38_checked : box21891_8_gram38.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram38_run (by decide +kernel)

def box21891_8_gram36 : Tree 12 := .split 10 0xb6a9a960946060727642a142a042704240515421 1 2 (92919088964973) box21891_8_gram37 box21891_8_gram38
private theorem box21891_8_gram36_checked : box21891_8_gram36.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box21891_8_gram36_run box21891_8_gram36_left_eq box21891_8_gram36_right_eq box21891_8_gram37_checked box21891_8_gram38_checked

private def box21891_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram35_right.bind (run row21891Orientation.signs 9 0xb6a9a940946060727642a042704240515421))).map Grid.toRows)
private def box21891_8_gram39_run0 : Option (Grid 12) := box21891_8_gram39_run0Rows.map Grid.ofRows
private theorem box21891_8_gram39_run0_eq : (box21891_8_gram35_right.bind (run row21891Orientation.signs 9 0xb6a9a940946060727642a042704240515421)) = box21891_8_gram39_run0 := by decide +kernel

private theorem box21891_8_gram39_run : box21891_8_gram35_right.bind (run row21891Orientation.signs 9 0xb6a9a940946060727642a042704240515421) = box21891_8_gram39_run0 :=
  box21891_8_gram39_run0_eq

private def box21891_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram39_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21891_8_gram39_left : Option (Grid 12) := box21891_8_gram39_leftRows.map Grid.ofRows
private theorem box21891_8_gram39_left_eq : splitChild? row21891Orientation.signs box21891_8_gram39_run0 0 0 1 2 (92919088964973) false = box21891_8_gram39_left := by decide +kernel

private def box21891_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_8_gram39_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21891_8_gram39_right : Option (Grid 12) := box21891_8_gram39_rightRows.map Grid.ofRows
private theorem box21891_8_gram39_right_eq : splitChild? row21891Orientation.signs box21891_8_gram39_run0 0 0 1 2 (92919088964973) true = box21891_8_gram39_right := by decide +kernel

private def box21891_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram39_left.bind (run row21891Orientation.signs 32 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460a940a640a2409240b296b3868675a354a154a054b28392439043637260726542a3427142704285327532813282714051a3418531542173215321432150213210))).map Grid.toRows)
private def box21891_8_gram40_run0 : Option (Grid 12) := box21891_8_gram40_run0Rows.map Grid.ofRows
private theorem box21891_8_gram40_run0_eq : (box21891_8_gram39_left.bind (run row21891Orientation.signs 32 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460a940a640a2409240b296b3868675a354a154a054b28392439043637260726542a3427142704285327532813282714051a3418531542173215321432150213210)) = box21891_8_gram40_run0 := by decide +kernel

private def box21891_8_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram40_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460))).map Grid.toRows)
private def box21891_8_gram40_run32 : Option (Grid 12) := box21891_8_gram40_run32Rows.map Grid.ofRows
private theorem box21891_8_gram40_run32_eq : (box21891_8_gram40_run0.bind (run row21891Orientation.signs 32 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460)) = box21891_8_gram40_run32 := by decide +kernel

private def box21891_8_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram40_run32.bind (run row21891Orientation.signs 7 0xb6858675b5a485a4b4a0b690b490))).map Grid.toRows)
private def box21891_8_gram40_run64 : Option (Grid 12) := box21891_8_gram40_run64Rows.map Grid.ofRows
private theorem box21891_8_gram40_run64_eq : (box21891_8_gram40_run32.bind (run row21891Orientation.signs 7 0xb6858675b5a485a4b4a0b690b490)) = box21891_8_gram40_run64 := by decide +kernel

private theorem box21891_8_gram40_run : box21891_8_gram39_left.bind (run row21891Orientation.signs 71 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460a940a640a2409240b296b3868675a354a154a054b28392439043637260726542a3427142704285327532813282714051a3418531542173215321432150213210) = box21891_8_gram40_run64 :=
  run_from_eq row21891Orientation.signs 32 39 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460a940a640a2409240b296b3868675a354a154a054b28392439043637260726542a3427142704285327532813282714051a3418531542173215321432150213210 box21891_8_gram40_run0_eq (run_from_eq row21891Orientation.signs 32 7 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460 box21891_8_gram40_run32_eq (box21891_8_gram40_run64_eq))

def box21891_8_gram40 : Tree 12 := .close 71 0xb6858675b5a485a4b4a0b690b490849098baa8b9a0b9b0a9a9b6b0a6b4a5b065b5a48493b583b083b3a29871a821b690b490a94098bab5a6b283b08391439043b3a29762803285718271a8219460a940a640a2409240b296b3868675a354a154a054b28392439043637260726542a3427142704285327532813282714051a3418531542173215321432150213210
private theorem box21891_8_gram40_checked : box21891_8_gram40.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box21891_8_gram40_run (by decide +kernel)

private def box21891_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram39_right.bind (run row21891Orientation.signs 32 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a94021303210b2968675a154a054b2838073a2539243904360726542a342a1427042853275328432703282714051a341853182315421732153214321502121303210))).map Grid.toRows)
private def box21891_8_gram41_run0 : Option (Grid 12) := box21891_8_gram41_run0Rows.map Grid.ofRows
private theorem box21891_8_gram41_run0_eq : (box21891_8_gram39_right.bind (run row21891Orientation.signs 32 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a94021303210b2968675a154a054b2838073a2539243904360726542a342a1427042853275328432703282714051a341853182315421732153214321502121303210)) = box21891_8_gram41_run0 := by decide +kernel

private def box21891_8_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_8_gram41_run0.bind (run row21891Orientation.signs 24 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a940))).map Grid.toRows)
private def box21891_8_gram41_run32 : Option (Grid 12) := box21891_8_gram41_run32Rows.map Grid.ofRows
private theorem box21891_8_gram41_run32_eq : (box21891_8_gram41_run0.bind (run row21891Orientation.signs 24 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a940)) = box21891_8_gram41_run32 := by decide +kernel

private theorem box21891_8_gram41_run : box21891_8_gram39_right.bind (run row21891Orientation.signs 56 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a94021303210b2968675a154a054b2838073a2539243904360726542a342a1427042853275328432703282714051a341853182315421732153214321502121303210) = box21891_8_gram41_run32 :=
  run_from_eq row21891Orientation.signs 32 24 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a94021303210b2968675a154a054b2838073a2539243904360726542a342a1427042853275328432703282714051a341853182315421732153214321502121303210 box21891_8_gram41_run0_eq (box21891_8_gram41_run32_eq)

def box21891_8_gram41 : Tree 12 := .close 56 0xb0a4b0848493a0514051b4a0b490946098bab065a154b583b0839043b3a265725421a32143215021a86098609460a94021303210b2968675a154a054b2838073a2539243904360726542a342a1427042853275328432703282714051a341853182315421732153214321502121303210
private theorem box21891_8_gram41_checked : box21891_8_gram41.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box21891_8_gram41_run (by decide +kernel)

def box21891_8_gram39 : Tree 12 := .split 9 0xb6a9a940946060727642a042704240515421 1 2 (92919088964973) box21891_8_gram40 box21891_8_gram41
private theorem box21891_8_gram39_checked : box21891_8_gram39.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram39_run box21891_8_gram39_left_eq box21891_8_gram39_right_eq box21891_8_gram40_checked box21891_8_gram41_checked

def box21891_8_gram35 : Tree 12 := .split 2 0x54314321 2 4 (-74912152061080) box21891_8_gram36 box21891_8_gram39
private theorem box21891_8_gram35_checked : box21891_8_gram35.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram35_run box21891_8_gram35_left_eq box21891_8_gram35_right_eq box21891_8_gram36_checked box21891_8_gram39_checked

def box21891_8_gram29 : Tree 12 := .split 27 0xa0517532813271328032703253718271823173215021213032108132713282712130321021303210a341823121303210a14221303210 2 4 (-85448375593677) box21891_8_gram30 box21891_8_gram35
theorem box21891_8_gram29_checked : box21891_8_gram29.checkToFrom row21891Orientation.signs (fun _ => false) box21891_8_gram11_right = true :=
  Tree.checkToFrom_split_eq box21891_8_gram29_run box21891_8_gram29_left_eq box21891_8_gram29_right_eq box21891_8_gram30_checked box21891_8_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
