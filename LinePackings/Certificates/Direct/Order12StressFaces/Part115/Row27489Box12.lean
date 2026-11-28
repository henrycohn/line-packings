module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27489_12_start : Option (Grid 12) := box27489_12_startRows.map Grid.ofRows
private theorem box27489_12_start_eq : (some (angleStart row27489Pattern row27489Cuts (208221114021707, 208590549928640))) = box27489_12_start := by decide +kernel

private def box27489_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_start.bind (run row27489Orientation.signs 2 0x70944390))).map Grid.toRows)
private def box27489_12_gram0_run0 : Option (Grid 12) := box27489_12_gram0_run0Rows.map Grid.ofRows
private theorem box27489_12_gram0_run0_eq : (box27489_12_start.bind (run row27489Orientation.signs 2 0x70944390)) = box27489_12_gram0_run0 := by decide +kernel

private theorem box27489_12_gram0_run : box27489_12_start.bind (run row27489Orientation.signs 2 0x70944390) = box27489_12_gram0_run0 :=
  box27489_12_gram0_run0_eq

private def box27489_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram0_run0 0 0 1 7 (-114617941795615) false).map Grid.toRows)
private def box27489_12_gram0_left : Option (Grid 12) := box27489_12_gram0_leftRows.map Grid.ofRows
private theorem box27489_12_gram0_left_eq : splitChild? row27489Orientation.signs box27489_12_gram0_run0 0 0 1 7 (-114617941795615) false = box27489_12_gram0_left := by decide +kernel

private def box27489_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram0_run0 0 0 1 7 (-114617941795615) true).map Grid.toRows)
private def box27489_12_gram0_right : Option (Grid 12) := box27489_12_gram0_rightRows.map Grid.ofRows
private theorem box27489_12_gram0_right_eq : splitChild? row27489Orientation.signs box27489_12_gram0_run0 0 0 1 7 (-114617941795615) true = box27489_12_gram0_right := by decide +kernel

private def box27489_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram0_left.bind (run row27489Orientation.signs 15 0x50212130321021303210a175617471302130a287a7818271327170417621))).map Grid.toRows)
private def box27489_12_gram1_run0 : Option (Grid 12) := box27489_12_gram1_run0Rows.map Grid.ofRows
private theorem box27489_12_gram1_run0_eq : (box27489_12_gram0_left.bind (run row27489Orientation.signs 15 0x50212130321021303210a175617471302130a287a7818271327170417621)) = box27489_12_gram1_run0 := by decide +kernel

private theorem box27489_12_gram1_run : box27489_12_gram0_left.bind (run row27489Orientation.signs 15 0x50212130321021303210a175617471302130a287a7818271327170417621) = box27489_12_gram1_run0 :=
  box27489_12_gram1_run0_eq

private def box27489_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram1_run0 0 0 0 7 (83000790254019) false).map Grid.toRows)
private def box27489_12_gram1_left : Option (Grid 12) := box27489_12_gram1_leftRows.map Grid.ofRows
private theorem box27489_12_gram1_left_eq : splitChild? row27489Orientation.signs box27489_12_gram1_run0 0 0 0 7 (83000790254019) false = box27489_12_gram1_left := by decide +kernel

private def box27489_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram1_run0 0 0 0 7 (83000790254019) true).map Grid.toRows)
private def box27489_12_gram1_right : Option (Grid 12) := box27489_12_gram1_rightRows.map Grid.ofRows
private theorem box27489_12_gram1_right_eq : splitChild? row27489Orientation.signs box27489_12_gram1_run0 0 0 0 7 (83000790254019) true = box27489_12_gram1_right := by decide +kernel

private def box27489_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130))).map Grid.toRows)
private def box27489_12_gram2_run0 : Option (Grid 12) := box27489_12_gram2_run0Rows.map Grid.ofRows
private theorem box27489_12_gram2_run0_eq : (box27489_12_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130)) = box27489_12_gram2_run0 := by decide +kernel

private theorem box27489_12_gram2_run : box27489_12_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130) = box27489_12_gram2_run0 :=
  box27489_12_gram2_run0_eq

private def box27489_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram2_run0 0 0 0 7 (54794475869238) false).map Grid.toRows)
private def box27489_12_gram2_left : Option (Grid 12) := box27489_12_gram2_leftRows.map Grid.ofRows
private theorem box27489_12_gram2_left_eq : splitChild? row27489Orientation.signs box27489_12_gram2_run0 0 0 0 7 (54794475869238) false = box27489_12_gram2_left := by decide +kernel

private def box27489_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram2_run0 0 0 0 7 (54794475869238) true).map Grid.toRows)
private def box27489_12_gram2_right : Option (Grid 12) := box27489_12_gram2_rightRows.map Grid.ofRows
private theorem box27489_12_gram2_right_eq : splitChild? row27489Orientation.signs box27489_12_gram2_run0 0 0 0 7 (54794475869238) true = box27489_12_gram2_right := by decide +kernel

private def box27489_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram2_left.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a28140316521632153215021957054707350435021303210639543759265957392735273907350739653925365216321502195705470537073502130732063203210507353216021502195402130957395415470927032707320))).map Grid.toRows)
private def box27489_12_gram3_run0 : Option (Grid 12) := box27489_12_gram3_run0Rows.map Grid.ofRows
private theorem box27489_12_gram3_run0_eq : (box27489_12_gram2_left.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a28140316521632153215021957054707350435021303210639543759265957392735273907350739653925365216321502195705470537073502130732063203210507353216021502195402130957395415470927032707320)) = box27489_12_gram3_run0 := by decide +kernel

private def box27489_12_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram3_run0.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a281403165216321532150219570547073504350213032106395))).map Grid.toRows)
private def box27489_12_gram3_run32 : Option (Grid 12) := box27489_12_gram3_run32Rows.map Grid.ofRows
private theorem box27489_12_gram3_run32_eq : (box27489_12_gram3_run0.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a281403165216321532150219570547073504350213032106395)) = box27489_12_gram3_run32 := by decide +kernel

private def box27489_12_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram3_run32.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521))).map Grid.toRows)
private def box27489_12_gram3_run64 : Option (Grid 12) := box27489_12_gram3_run64Rows.map Grid.ofRows
private theorem box27489_12_gram3_run64_eq : (box27489_12_gram3_run32.bind (run row27489Orientation.signs 32 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521)) = box27489_12_gram3_run64 := by decide +kernel

private def box27489_12_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram3_run64.bind (run row27489Orientation.signs 1 0x52a9))).map Grid.toRows)
private def box27489_12_gram3_run96 : Option (Grid 12) := box27489_12_gram3_run96Rows.map Grid.ofRows
private theorem box27489_12_gram3_run96_eq : (box27489_12_gram3_run64.bind (run row27489Orientation.signs 1 0x52a9)) = box27489_12_gram3_run96 := by decide +kernel

private theorem box27489_12_gram3_run : box27489_12_gram2_left.bind (run row27489Orientation.signs 97 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a28140316521632153215021957054707350435021303210639543759265957392735273907350739653925365216321502195705470537073502130732063203210507353216021502195402130957395415470927032707320) = box27489_12_gram3_run96 :=
  run_from_eq row27489Orientation.signs 32 65 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a28140316521632153215021957054707350435021303210639543759265957392735273907350739653925365216321502195705470537073502130732063203210507353216021502195402130957395415470927032707320 box27489_12_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 33 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a281403165216321532150219570547073504350213032106395 box27489_12_gram3_run32_eq (run_from_eq row27489Orientation.signs 32 1 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521 box27489_12_gram3_run64_eq (box27489_12_gram3_run96_eq)))

def box27489_12_gram3 : Tree 12 := .close 97 0x52a9a9b6926565936573527396537632a261a62165216321532195703270974021303210a6b9a9b663956174769395739073965376537053a952a2614031a6216521632153219570437032707350974021303210a6b963954375926592735273907396537053a952a28140316521632153215021957054707350435021303210639543759265957392735273907350739653925365216321502195705470537073502130732063203210507353216021502195402130957395415470927032707320
private theorem box27489_12_gram3_checked : box27489_12_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram3_run (by decide +kernel)

private def box27489_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130))).map Grid.toRows)
private def box27489_12_gram4_run0 : Option (Grid 12) := box27489_12_gram4_run0Rows.map Grid.ofRows
private theorem box27489_12_gram4_run0_eq : (box27489_12_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130)) = box27489_12_gram4_run0 := by decide +kernel

private theorem box27489_12_gram4_run : box27489_12_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130) = box27489_12_gram4_run0 :=
  box27489_12_gram4_run0_eq

private def box27489_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram4_run0 0 0 1 7 (-129170988688047) false).map Grid.toRows)
private def box27489_12_gram4_left : Option (Grid 12) := box27489_12_gram4_leftRows.map Grid.ofRows
private theorem box27489_12_gram4_left_eq : splitChild? row27489Orientation.signs box27489_12_gram4_run0 0 0 1 7 (-129170988688047) false = box27489_12_gram4_left := by decide +kernel

private def box27489_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram4_run0 0 0 1 7 (-129170988688047) true).map Grid.toRows)
private def box27489_12_gram4_right : Option (Grid 12) := box27489_12_gram4_rightRows.map Grid.ofRows
private theorem box27489_12_gram4_right_eq : splitChild? row27489Orientation.signs box27489_12_gram4_run0 0 0 1 7 (-129170988688047) true = box27489_12_gram4_right := by decide +kernel

private def box27489_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram4_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b6a97597649573a681a7519631862163219540213076203210a1756394609461749173217390735073867263726072a7815471437182713271a75170317621437032707310))).map Grid.toRows)
private def box27489_12_gram5_run0 : Option (Grid 12) := box27489_12_gram5_run0Rows.map Grid.ofRows
private theorem box27489_12_gram5_run0_eq : (box27489_12_gram4_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b6a97597649573a681a7519631862163219540213076203210a1756394609461749173217390735073867263726072a7815471437182713271a75170317621437032707310)) = box27489_12_gram5_run0 := by decide +kernel

private def box27489_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram5_run0.bind (run row27489Orientation.signs 5 0x96baa6b9a9b6a9759764))).map Grid.toRows)
private def box27489_12_gram5_run32 : Option (Grid 12) := box27489_12_gram5_run32Rows.map Grid.ofRows
private theorem box27489_12_gram5_run32_eq : (box27489_12_gram5_run0.bind (run row27489Orientation.signs 5 0x96baa6b9a9b6a9759764)) = box27489_12_gram5_run32 := by decide +kernel

private theorem box27489_12_gram5_run : box27489_12_gram4_left.bind (run row27489Orientation.signs 37 0x96baa6b9a9b6a97597649573a681a7519631862163219540213076203210a1756394609461749173217390735073867263726072a7815471437182713271a75170317621437032707310) = box27489_12_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 5 0x96baa6b9a9b6a97597649573a681a7519631862163219540213076203210a1756394609461749173217390735073867263726072a7815471437182713271a75170317621437032707310 box27489_12_gram5_run0_eq (box27489_12_gram5_run32_eq)

def box27489_12_gram5 : Tree 12 := .close 37 0x96baa6b9a9b6a97597649573a681a7519631862163219540213076203210a1756394609461749173217390735073867263726072a7815471437182713271a75170317621437032707310
private theorem box27489_12_gram5_checked : box27489_12_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram5_run (by decide +kernel)

private def box27489_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram4_right.bind (run row27489Orientation.signs 17 0x60949764925353414031967043509540762060949264504142314031435054714371))).map Grid.toRows)
private def box27489_12_gram6_run0 : Option (Grid 12) := box27489_12_gram6_run0Rows.map Grid.ofRows
private theorem box27489_12_gram6_run0_eq : (box27489_12_gram4_right.bind (run row27489Orientation.signs 17 0x60949764925353414031967043509540762060949264504142314031435054714371)) = box27489_12_gram6_run0 := by decide +kernel

private theorem box27489_12_gram6_run : box27489_12_gram4_right.bind (run row27489Orientation.signs 17 0x60949764925353414031967043509540762060949264504142314031435054714371) = box27489_12_gram6_run0 :=
  box27489_12_gram6_run0_eq

private def box27489_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram6_run0 0 0 0 7 (68897633061628) false).map Grid.toRows)
private def box27489_12_gram6_left : Option (Grid 12) := box27489_12_gram6_leftRows.map Grid.ofRows
private theorem box27489_12_gram6_left_eq : splitChild? row27489Orientation.signs box27489_12_gram6_run0 0 0 0 7 (68897633061628) false = box27489_12_gram6_left := by decide +kernel

private def box27489_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram6_run0 0 0 0 7 (68897633061628) true).map Grid.toRows)
private def box27489_12_gram6_right : Option (Grid 12) := box27489_12_gram6_rightRows.map Grid.ofRows
private theorem box27489_12_gram6_right_eq : splitChild? row27489Orientation.signs box27489_12_gram6_run0 0 0 0 7 (68897633061628) true = box27489_12_gram6_right := by decide +kernel

private def box27489_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram6_left.bind (run row27489Orientation.signs 32 0x913232619231632191303210639591756394619465746174926421939053907291529532425195415341927042704350913076203210529760949764926490735073967290724251534140317621652160215021927042704350213076203210529760949174617497649264907350739672907295324251534140317621602150219270427043502130762032105297609461749764926490735073967242515341403160215021927042704350213076203210609497649264907350734271425153414031602150219670435021309764957350739670327076207310))).map Grid.toRows)
private def box27489_12_gram7_run0 : Option (Grid 12) := box27489_12_gram7_run0Rows.map Grid.ofRows
private theorem box27489_12_gram7_run0_eq : (box27489_12_gram6_left.bind (run row27489Orientation.signs 32 0x913232619231632191303210639591756394619465746174926421939053907291529532425195415341927042704350913076203210529760949764926490735073967290724251534140317621652160215021927042704350213076203210529760949174617497649264907350739672907295324251534140317621602150219270427043502130762032105297609461749764926490735073967242515341403160215021927042704350213076203210609497649264907350734271425153414031602150219670435021309764957350739670327076207310)) = box27489_12_gram7_run0 := by decide +kernel

private def box27489_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram7_run0.bind (run row27489Orientation.signs 32 0x9132326192316321913032106395917563946194657461749264219390539072915295324251954153419270427043509130762032105297609497649264907350739672907242515341403176216521602150219270427043502130762032105297609491746174976492649073507396729072953242515341403176216021502192704270435021307620321052976094617497649264907350739672))).map Grid.toRows)
private def box27489_12_gram7_run32 : Option (Grid 12) := box27489_12_gram7_run32Rows.map Grid.ofRows
private theorem box27489_12_gram7_run32_eq : (box27489_12_gram7_run0.bind (run row27489Orientation.signs 32 0x9132326192316321913032106395917563946194657461749264219390539072915295324251954153419270427043509130762032105297609497649264907350739672907242515341403176216521602150219270427043502130762032105297609491746174976492649073507396729072953242515341403176216021502192704270435021307620321052976094617497649264907350739672)) = box27489_12_gram7_run32 := by decide +kernel

private def box27489_12_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram7_run32.bind (run row27489Orientation.signs 32 0x91323261923163219130321063959175639461946574617492642193905390729152953242519541534192704270435091307620321052976094976492649073507396729072425153414031762165216021502192704270435021307620))).map Grid.toRows)
private def box27489_12_gram7_run64 : Option (Grid 12) := box27489_12_gram7_run64Rows.map Grid.ofRows
private theorem box27489_12_gram7_run64_eq : (box27489_12_gram7_run32.bind (run row27489Orientation.signs 32 0x91323261923163219130321063959175639461946574617492642193905390729152953242519541534192704270435091307620321052976094976492649073507396729072425153414031762165216021502192704270435021307620)) = box27489_12_gram7_run64 := by decide +kernel

private def box27489_12_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram7_run64.bind (run row27489Orientation.signs 15 0x913232619231632191303210639591756394619465746174926421939053))).map Grid.toRows)
private def box27489_12_gram7_run96 : Option (Grid 12) := box27489_12_gram7_run96Rows.map Grid.ofRows
private theorem box27489_12_gram7_run96_eq : (box27489_12_gram7_run64.bind (run row27489Orientation.signs 15 0x913232619231632191303210639591756394619465746174926421939053)) = box27489_12_gram7_run96 := by decide +kernel

private theorem box27489_12_gram7_run : box27489_12_gram6_left.bind (run row27489Orientation.signs 111 0x913232619231632191303210639591756394619465746174926421939053907291529532425195415341927042704350913076203210529760949764926490735073967290724251534140317621652160215021927042704350213076203210529760949174617497649264907350739672907295324251534140317621602150219270427043502130762032105297609461749764926490735073967242515341403160215021927042704350213076203210609497649264907350734271425153414031602150219670435021309764957350739670327076207310) = box27489_12_gram7_run96 :=
  run_from_eq row27489Orientation.signs 32 79 0x913232619231632191303210639591756394619465746174926421939053907291529532425195415341927042704350913076203210529760949764926490735073967290724251534140317621652160215021927042704350213076203210529760949174617497649264907350739672907295324251534140317621602150219270427043502130762032105297609461749764926490735073967242515341403160215021927042704350213076203210609497649264907350734271425153414031602150219670435021309764957350739670327076207310 box27489_12_gram7_run0_eq (run_from_eq row27489Orientation.signs 32 47 0x9132326192316321913032106395917563946194657461749264219390539072915295324251954153419270427043509130762032105297609497649264907350739672907242515341403176216521602150219270427043502130762032105297609491746174976492649073507396729072953242515341403176216021502192704270435021307620321052976094617497649264907350739672 box27489_12_gram7_run32_eq (run_from_eq row27489Orientation.signs 32 15 0x91323261923163219130321063959175639461946574617492642193905390729152953242519541534192704270435091307620321052976094976492649073507396729072425153414031762165216021502192704270435021307620 box27489_12_gram7_run64_eq (box27489_12_gram7_run96_eq)))

def box27489_12_gram7 : Tree 12 := .close 111 0x913232619231632191303210639591756394619465746174926421939053907291529532425195415341927042704350913076203210529760949764926490735073967290724251534140317621652160215021927042704350213076203210529760949174617497649264907350739672907295324251534140317621602150219270427043502130762032105297609461749764926490735073967242515341403160215021927042704350213076203210609497649264907350734271425153414031602150219670435021309764957350739670327076207310
private theorem box27489_12_gram7_checked : box27489_12_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram7_run (by decide +kernel)

private def box27489_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310))).map Grid.toRows)
private def box27489_12_gram8_run0 : Option (Grid 12) := box27489_12_gram8_run0Rows.map Grid.ofRows
private theorem box27489_12_gram8_run0_eq : (box27489_12_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310)) = box27489_12_gram8_run0 := by decide +kernel

private theorem box27489_12_gram8_run : box27489_12_gram6_right.bind (run row27489Orientation.signs 8 0x70969764907360729670764076207310) = box27489_12_gram8_run0 :=
  box27489_12_gram8_run0_eq

def box27489_12_gram8 : Tree 12 := .close 8 0x70969764907360729670764076207310
private theorem box27489_12_gram8_checked : box27489_12_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram8_run (by decide +kernel)

def box27489_12_gram6 : Tree 12 := .split 17 0x60949764925353414031967043509540762060949264504142314031435054714371 0 7 (68897633061628) box27489_12_gram7 box27489_12_gram8
private theorem box27489_12_gram6_checked : box27489_12_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram6_run box27489_12_gram6_left_eq box27489_12_gram6_right_eq box27489_12_gram7_checked box27489_12_gram8_checked

def box27489_12_gram4 : Tree 12 := .split 10 0x9670762060949670762060949670957360727130 1 7 (-129170988688047) box27489_12_gram5 box27489_12_gram6
private theorem box27489_12_gram4_checked : box27489_12_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram4_run box27489_12_gram4_left_eq box27489_12_gram4_right_eq box27489_12_gram5_checked box27489_12_gram6_checked

def box27489_12_gram2 : Tree 12 := .split 5 0x95419173547173217130 0 7 (54794475869238) box27489_12_gram3 box27489_12_gram4
private theorem box27489_12_gram2_checked : box27489_12_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram2_run box27489_12_gram2_left_eq box27489_12_gram2_right_eq box27489_12_gram3_checked box27489_12_gram4_checked

private def box27489_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram1_right.bind (run row27489Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27489_12_gram9_run0 : Option (Grid 12) := box27489_12_gram9_run0Rows.map Grid.ofRows
private theorem box27489_12_gram9_run0_eq : (box27489_12_gram1_right.bind (run row27489Orientation.signs 1 0x3071)) = box27489_12_gram9_run0 := by decide +kernel

private theorem box27489_12_gram9_run : box27489_12_gram1_right.bind (run row27489Orientation.signs 1 0x3071) = box27489_12_gram9_run0 :=
  box27489_12_gram9_run0_eq

def box27489_12_gram9 : Tree 12 := .close 1 0x3071
private theorem box27489_12_gram9_checked : box27489_12_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram9_run (by decide +kernel)

def box27489_12_gram1 : Tree 12 := .split 15 0x50212130321021303210a175617471302130a287a7818271327170417621 0 7 (83000790254019) box27489_12_gram2 box27489_12_gram9
private theorem box27489_12_gram1_checked : box27489_12_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram1_run box27489_12_gram1_left_eq box27489_12_gram1_right_eq box27489_12_gram2_checked box27489_12_gram9_checked

private def box27489_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram0_right.bind (run row27489Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27489_12_gram10_run0 : Option (Grid 12) := box27489_12_gram10_run0Rows.map Grid.ofRows
private theorem box27489_12_gram10_run0_eq : (box27489_12_gram0_right.bind (run row27489Orientation.signs 1 0x9174)) = box27489_12_gram10_run0 := by decide +kernel

private theorem box27489_12_gram10_run : box27489_12_gram0_right.bind (run row27489Orientation.signs 1 0x9174) = box27489_12_gram10_run0 :=
  box27489_12_gram10_run0_eq

private def box27489_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram10_run0 0 0 0 7 (104170269897173) false).map Grid.toRows)
private def box27489_12_gram10_left : Option (Grid 12) := box27489_12_gram10_leftRows.map Grid.ofRows
private theorem box27489_12_gram10_left_eq : splitChild? row27489Orientation.signs box27489_12_gram10_run0 0 0 0 7 (104170269897173) false = box27489_12_gram10_left := by decide +kernel

private def box27489_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram10_run0 0 0 0 7 (104170269897173) true).map Grid.toRows)
private def box27489_12_gram10_right : Option (Grid 12) := box27489_12_gram10_rightRows.map Grid.ofRows
private theorem box27489_12_gram10_right_eq : splitChild? row27489Orientation.signs box27489_12_gram10_run0 0 0 0 7 (104170269897173) true = box27489_12_gram10_right := by decide +kernel

private theorem box27489_12_gram11_run : box27489_12_gram10_left.bind (run row27489Orientation.signs 0 0x0) = box27489_12_gram10_left :=
  run_from_zero row27489Orientation.signs 0 box27489_12_gram10_left

private def box27489_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram10_left 0 0 1 7 (-72635279650692) false).map Grid.toRows)
private def box27489_12_gram11_left : Option (Grid 12) := box27489_12_gram11_leftRows.map Grid.ofRows
private theorem box27489_12_gram11_left_eq : splitChild? row27489Orientation.signs box27489_12_gram10_left 0 0 1 7 (-72635279650692) false = box27489_12_gram11_left := by decide +kernel

private def box27489_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram10_left 0 0 1 7 (-72635279650692) true).map Grid.toRows)
private def box27489_12_gram11_right : Option (Grid 12) := box27489_12_gram11_rightRows.map Grid.ofRows
private theorem box27489_12_gram11_right_eq : splitChild? row27489Orientation.signs box27489_12_gram10_left 0 0 1 7 (-72635279650692) true = box27489_12_gram11_right := by decide +kernel

private theorem box27489_12_gram12_run : box27489_12_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_12_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_12_gram11_left

private def box27489_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram11_left 0 0 0 7 (65379215690815) false).map Grid.toRows)
private def box27489_12_gram12_left : Option (Grid 12) := box27489_12_gram12_leftRows.map Grid.ofRows
private theorem box27489_12_gram12_left_eq : splitChild? row27489Orientation.signs box27489_12_gram11_left 0 0 0 7 (65379215690815) false = box27489_12_gram12_left := by decide +kernel

private def box27489_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram11_left 0 0 0 7 (65379215690815) true).map Grid.toRows)
private def box27489_12_gram12_right : Option (Grid 12) := box27489_12_gram12_rightRows.map Grid.ofRows
private theorem box27489_12_gram12_right_eq : splitChild? row27489Orientation.signs box27489_12_gram11_left 0 0 0 7 (65379215690815) true = box27489_12_gram12_right := by decide +kernel

private def box27489_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram12_left.bind (run row27489Orientation.signs 22 0x3210425121307320321054717621602150212130321021303210213032102130632032102130609496713270))).map Grid.toRows)
private def box27489_12_gram13_run0 : Option (Grid 12) := box27489_12_gram13_run0Rows.map Grid.ofRows
private theorem box27489_12_gram13_run0_eq : (box27489_12_gram12_left.bind (run row27489Orientation.signs 22 0x3210425121307320321054717621602150212130321021303210213032102130632032102130609496713270)) = box27489_12_gram13_run0 := by decide +kernel

private theorem box27489_12_gram13_run : box27489_12_gram12_left.bind (run row27489Orientation.signs 22 0x3210425121307320321054717621602150212130321021303210213032102130632032102130609496713270) = box27489_12_gram13_run0 :=
  box27489_12_gram13_run0_eq

private def box27489_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram13_run0 0 0 0 7 (45983688587636) false).map Grid.toRows)
private def box27489_12_gram13_left : Option (Grid 12) := box27489_12_gram13_leftRows.map Grid.ofRows
private theorem box27489_12_gram13_left_eq : splitChild? row27489Orientation.signs box27489_12_gram13_run0 0 0 0 7 (45983688587636) false = box27489_12_gram13_left := by decide +kernel

private def box27489_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram13_run0 0 0 0 7 (45983688587636) true).map Grid.toRows)
private def box27489_12_gram13_right : Option (Grid 12) := box27489_12_gram13_rightRows.map Grid.ofRows
private theorem box27489_12_gram13_right_eq : splitChild? row27489Orientation.signs box27489_12_gram13_run0 0 0 0 7 (45983688587636) true = box27489_12_gram13_right := by decide +kernel

private def box27489_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_12_gram14_run0 : Option (Grid 12) := box27489_12_gram14_run0Rows.map Grid.ofRows
private theorem box27489_12_gram14_run0_eq : (box27489_12_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_12_gram14_run0 := by decide +kernel

private theorem box27489_12_gram14_run : box27489_12_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_12_gram14_run0 :=
  box27489_12_gram14_run0_eq

def box27489_12_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_12_gram14_checked : box27489_12_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram14_run (by decide +kernel)

private def box27489_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram13_right.bind (run row27489Orientation.signs 32 0x21939173916363216120639560949764916496539532657140519541923176216521632191707130213073205310321063956574617497649264965365714271507195417621652163215321502195704270764095402130639460946174507354714371407195419670637043703270917071307310))).map Grid.toRows)
private def box27489_12_gram15_run0 : Option (Grid 12) := box27489_12_gram15_run0Rows.map Grid.ofRows
private theorem box27489_12_gram15_run0_eq : (box27489_12_gram13_right.bind (run row27489Orientation.signs 32 0x21939173916363216120639560949764916496539532657140519541923176216521632191707130213073205310321063956574617497649264965365714271507195417621652163215321502195704270764095402130639460946174507354714371407195419670637043703270917071307310)) = box27489_12_gram15_run0 := by decide +kernel

private def box27489_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram15_run0.bind (run row27489Orientation.signs 27 0x219391739163632161206395609497649164965395326571405195419231762165216321917071302130732053103210639565746174))).map Grid.toRows)
private def box27489_12_gram15_run32 : Option (Grid 12) := box27489_12_gram15_run32Rows.map Grid.ofRows
private theorem box27489_12_gram15_run32_eq : (box27489_12_gram15_run0.bind (run row27489Orientation.signs 27 0x219391739163632161206395609497649164965395326571405195419231762165216321917071302130732053103210639565746174)) = box27489_12_gram15_run32 := by decide +kernel

private theorem box27489_12_gram15_run : box27489_12_gram13_right.bind (run row27489Orientation.signs 59 0x21939173916363216120639560949764916496539532657140519541923176216521632191707130213073205310321063956574617497649264965365714271507195417621652163215321502195704270764095402130639460946174507354714371407195419670637043703270917071307310) = box27489_12_gram15_run32 :=
  run_from_eq row27489Orientation.signs 32 27 0x21939173916363216120639560949764916496539532657140519541923176216521632191707130213073205310321063956574617497649264965365714271507195417621652163215321502195704270764095402130639460946174507354714371407195419670637043703270917071307310 box27489_12_gram15_run0_eq (box27489_12_gram15_run32_eq)

def box27489_12_gram15 : Tree 12 := .close 59 0x21939173916363216120639560949764916496539532657140519541923176216521632191707130213073205310321063956574617497649264965365714271507195417621652163215321502195704270764095402130639460946174507354714371407195419670637043703270917071307310
private theorem box27489_12_gram15_checked : box27489_12_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram15_run (by decide +kernel)

def box27489_12_gram13 : Tree 12 := .split 22 0x3210425121307320321054717621602150212130321021303210213032102130632032102130609496713270 0 7 (45983688587636) box27489_12_gram14 box27489_12_gram15
private theorem box27489_12_gram13_checked : box27489_12_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram13_run box27489_12_gram13_left_eq box27489_12_gram13_right_eq box27489_12_gram14_checked box27489_12_gram15_checked

private theorem box27489_12_gram16_run : box27489_12_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_12_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_12_gram12_right

private def box27489_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram12_right 0 0 1 7 (-93626610723154) false).map Grid.toRows)
private def box27489_12_gram16_left : Option (Grid 12) := box27489_12_gram16_leftRows.map Grid.ofRows
private theorem box27489_12_gram16_left_eq : splitChild? row27489Orientation.signs box27489_12_gram12_right 0 0 1 7 (-93626610723154) false = box27489_12_gram16_left := by decide +kernel

private def box27489_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram12_right 0 0 1 7 (-93626610723154) true).map Grid.toRows)
private def box27489_12_gram16_right : Option (Grid 12) := box27489_12_gram16_rightRows.map Grid.ofRows
private theorem box27489_12_gram16_right_eq : splitChild? row27489Orientation.signs box27489_12_gram12_right 0 0 1 7 (-93626610723154) true = box27489_12_gram16_right := by decide +kernel

private def box27489_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram16_left.bind (run row27489Orientation.signs 32 0x91749764926496709540321097649541502196702160762042766072764076206094607296707640762060949670762060949670762060949670762060949670607254717621))).map Grid.toRows)
private def box27489_12_gram17_run0 : Option (Grid 12) := box27489_12_gram17_run0Rows.map Grid.ofRows
private theorem box27489_12_gram17_run0_eq : (box27489_12_gram16_left.bind (run row27489Orientation.signs 32 0x91749764926496709540321097649541502196702160762042766072764076206094607296707640762060949670762060949670762060949670762060949670607254717621)) = box27489_12_gram17_run0 := by decide +kernel

private def box27489_12_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram17_run0.bind (run row27489Orientation.signs 3 0x917497649264))).map Grid.toRows)
private def box27489_12_gram17_run32 : Option (Grid 12) := box27489_12_gram17_run32Rows.map Grid.ofRows
private theorem box27489_12_gram17_run32_eq : (box27489_12_gram17_run0.bind (run row27489Orientation.signs 3 0x917497649264)) = box27489_12_gram17_run32 := by decide +kernel

private theorem box27489_12_gram17_run : box27489_12_gram16_left.bind (run row27489Orientation.signs 35 0x91749764926496709540321097649541502196702160762042766072764076206094607296707640762060949670762060949670762060949670762060949670607254717621) = box27489_12_gram17_run32 :=
  run_from_eq row27489Orientation.signs 32 3 0x91749764926496709540321097649541502196702160762042766072764076206094607296707640762060949670762060949670762060949670762060949670607254717621 box27489_12_gram17_run0_eq (box27489_12_gram17_run32_eq)

private def box27489_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram17_run32 0 0 0 7 (84774742793994) false).map Grid.toRows)
private def box27489_12_gram17_left : Option (Grid 12) := box27489_12_gram17_leftRows.map Grid.ofRows
private theorem box27489_12_gram17_left_eq : splitChild? row27489Orientation.signs box27489_12_gram17_run32 0 0 0 7 (84774742793994) false = box27489_12_gram17_left := by decide +kernel

private def box27489_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram17_run32 0 0 0 7 (84774742793994) true).map Grid.toRows)
private def box27489_12_gram17_right : Option (Grid 12) := box27489_12_gram17_rightRows.map Grid.ofRows
private theorem box27489_12_gram17_right_eq : splitChild? row27489Orientation.signs box27489_12_gram17_run32 0 0 0 7 (84774742793994) true = box27489_12_gram17_right := by decide +kernel

private def box27489_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram17_left.bind (run row27489Orientation.signs 16 0x2130321050214270213032104297927021309174976492539541967032707620))).map Grid.toRows)
private def box27489_12_gram18_run0 : Option (Grid 12) := box27489_12_gram18_run0Rows.map Grid.ofRows
private theorem box27489_12_gram18_run0_eq : (box27489_12_gram17_left.bind (run row27489Orientation.signs 16 0x2130321050214270213032104297927021309174976492539541967032707620)) = box27489_12_gram18_run0 := by decide +kernel

private theorem box27489_12_gram18_run : box27489_12_gram17_left.bind (run row27489Orientation.signs 16 0x2130321050214270213032104297927021309174976492539541967032707620) = box27489_12_gram18_run0 :=
  box27489_12_gram18_run0_eq

private def box27489_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram18_run0 0 0 1 7 (-104122276259385) false).map Grid.toRows)
private def box27489_12_gram18_left : Option (Grid 12) := box27489_12_gram18_leftRows.map Grid.ofRows
private theorem box27489_12_gram18_left_eq : splitChild? row27489Orientation.signs box27489_12_gram18_run0 0 0 1 7 (-104122276259385) false = box27489_12_gram18_left := by decide +kernel

private def box27489_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram18_run0 0 0 1 7 (-104122276259385) true).map Grid.toRows)
private def box27489_12_gram18_right : Option (Grid 12) := box27489_12_gram18_rightRows.map Grid.ofRows
private theorem box27489_12_gram18_right_eq : splitChild? row27489Orientation.signs box27489_12_gram18_run0 0 0 1 7 (-104122276259385) true = box27489_12_gram18_right := by decide +kernel

private def box27489_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram18_left.bind (run row27489Orientation.signs 32 0x97607640762070969076609490539072607240519541534150217690967043507640954021307620321050973295609497649264916490539672907260724251954153415021927043507640954021307620321052975097329560946174976492649164967290726072425195415341502192704350764095409130213076205297509732956094617497649264967290724251954153414350954076205297509791749764926496726072425195414270764095407620609492645471437142714071))).map Grid.toRows)
private def box27489_12_gram19_run0 : Option (Grid 12) := box27489_12_gram19_run0Rows.map Grid.ofRows
private theorem box27489_12_gram19_run0_eq : (box27489_12_gram18_left.bind (run row27489Orientation.signs 32 0x97607640762070969076609490539072607240519541534150217690967043507640954021307620321050973295609497649264916490539672907260724251954153415021927043507640954021307620321052975097329560946174976492649164967290726072425195415341502192704350764095409130213076205297509732956094617497649264967290724251954153414350954076205297509791749764926496726072425195414270764095407620609492645471437142714071)) = box27489_12_gram19_run0 := by decide +kernel

private def box27489_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram19_run0.bind (run row27489Orientation.signs 32 0x976076407620709690766094905390726072405195415341502176909670435076409540213076203210509732956094976492649164905396729072607242519541534150219270435076409540213076203210529750973295609461749764926491649672907260724251954153415021927043507640954091302130762052975097))).map Grid.toRows)
private def box27489_12_gram19_run32 : Option (Grid 12) := box27489_12_gram19_run32Rows.map Grid.ofRows
private theorem box27489_12_gram19_run32_eq : (box27489_12_gram19_run0.bind (run row27489Orientation.signs 32 0x976076407620709690766094905390726072405195415341502176909670435076409540213076203210509732956094976492649164905396729072607242519541534150219270435076409540213076203210529750973295609461749764926491649672907260724251954153415021927043507640954091302130762052975097)) = box27489_12_gram19_run32 := by decide +kernel

private def box27489_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram19_run32.bind (run row27489Orientation.signs 32 0x9760764076207096907660949053907260724051954153415021769096704350764095402130762032105097329560949764926491649053967290726072425195415341))).map Grid.toRows)
private def box27489_12_gram19_run64 : Option (Grid 12) := box27489_12_gram19_run64Rows.map Grid.ofRows
private theorem box27489_12_gram19_run64_eq : (box27489_12_gram19_run32.bind (run row27489Orientation.signs 32 0x9760764076207096907660949053907260724051954153415021769096704350764095402130762032105097329560949764926491649053967290726072425195415341)) = box27489_12_gram19_run64 := by decide +kernel

private def box27489_12_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram19_run64.bind (run row27489Orientation.signs 2 0x97607640))).map Grid.toRows)
private def box27489_12_gram19_run96 : Option (Grid 12) := box27489_12_gram19_run96Rows.map Grid.ofRows
private theorem box27489_12_gram19_run96_eq : (box27489_12_gram19_run64.bind (run row27489Orientation.signs 2 0x97607640)) = box27489_12_gram19_run96 := by decide +kernel

private theorem box27489_12_gram19_run : box27489_12_gram18_left.bind (run row27489Orientation.signs 98 0x97607640762070969076609490539072607240519541534150217690967043507640954021307620321050973295609497649264916490539672907260724251954153415021927043507640954021307620321052975097329560946174976492649164967290726072425195415341502192704350764095409130213076205297509732956094617497649264967290724251954153414350954076205297509791749764926496726072425195414270764095407620609492645471437142714071) = box27489_12_gram19_run96 :=
  run_from_eq row27489Orientation.signs 32 66 0x97607640762070969076609490539072607240519541534150217690967043507640954021307620321050973295609497649264916490539672907260724251954153415021927043507640954021307620321052975097329560946174976492649164967290726072425195415341502192704350764095409130213076205297509732956094617497649264967290724251954153414350954076205297509791749764926496726072425195414270764095407620609492645471437142714071 box27489_12_gram19_run0_eq (run_from_eq row27489Orientation.signs 32 34 0x976076407620709690766094905390726072405195415341502176909670435076409540213076203210509732956094976492649164905396729072607242519541534150219270435076409540213076203210529750973295609461749764926491649672907260724251954153415021927043507640954091302130762052975097 box27489_12_gram19_run32_eq (run_from_eq row27489Orientation.signs 32 2 0x9760764076207096907660949053907260724051954153415021769096704350764095402130762032105097329560949764926491649053967290726072425195415341 box27489_12_gram19_run64_eq (box27489_12_gram19_run96_eq)))

def box27489_12_gram19 : Tree 12 := .close 98 0x97607640762070969076609490539072607240519541534150217690967043507640954021307620321050973295609497649264916490539672907260724251954153415021927043507640954021307620321052975097329560946174976492649164967290726072425195415341502192704350764095409130213076205297509732956094617497649264967290724251954153414350954076205297509791749764926496726072425195414270764095407620609492645471437142714071
private theorem box27489_12_gram19_checked : box27489_12_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram19_run (by decide +kernel)

private def box27489_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071))).map Grid.toRows)
private def box27489_12_gram20_run0 : Option (Grid 12) := box27489_12_gram20_run0Rows.map Grid.ofRows
private theorem box27489_12_gram20_run0_eq : (box27489_12_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071)) = box27489_12_gram20_run0 := by decide +kernel

private theorem box27489_12_gram20_run : box27489_12_gram18_right.bind (run row27489Orientation.signs 6 0x709660727640762060944071) = box27489_12_gram20_run0 :=
  box27489_12_gram20_run0_eq

def box27489_12_gram20 : Tree 12 := .close 6 0x709660727640762060944071
private theorem box27489_12_gram20_checked : box27489_12_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram20_run (by decide +kernel)

def box27489_12_gram18 : Tree 12 := .split 16 0x2130321050214270213032104297927021309174976492539541967032707620 1 7 (-104122276259385) box27489_12_gram19 box27489_12_gram20
private theorem box27489_12_gram18_checked : box27489_12_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram18_run box27489_12_gram18_left_eq box27489_12_gram18_right_eq box27489_12_gram19_checked box27489_12_gram20_checked

private def box27489_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram17_right.bind (run row27489Orientation.signs 5 0x70966072967076407620))).map Grid.toRows)
private def box27489_12_gram21_run0 : Option (Grid 12) := box27489_12_gram21_run0Rows.map Grid.ofRows
private theorem box27489_12_gram21_run0_eq : (box27489_12_gram17_right.bind (run row27489Orientation.signs 5 0x70966072967076407620)) = box27489_12_gram21_run0 := by decide +kernel

private theorem box27489_12_gram21_run : box27489_12_gram17_right.bind (run row27489Orientation.signs 5 0x70966072967076407620) = box27489_12_gram21_run0 :=
  box27489_12_gram21_run0_eq

def box27489_12_gram21 : Tree 12 := .close 5 0x70966072967076407620
private theorem box27489_12_gram21_checked : box27489_12_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram21_run (by decide +kernel)

def box27489_12_gram17 : Tree 12 := .split 35 0x91749764926496709540321097649541502196702160762042766072764076206094607296707640762060949670762060949670762060949670762060949670607254717621 0 7 (84774742793994) box27489_12_gram18 box27489_12_gram21
private theorem box27489_12_gram17_checked : box27489_12_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram17_run box27489_12_gram17_left_eq box27489_12_gram17_right_eq box27489_12_gram18_checked box27489_12_gram21_checked

private def box27489_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram16_right.bind (run row27489Orientation.signs 30 0x926442979764967092709253954132109265657491749764607276419541967091746174976496702160762060949670762060946072967154717641))).map Grid.toRows)
private def box27489_12_gram22_run0 : Option (Grid 12) := box27489_12_gram22_run0Rows.map Grid.ofRows
private theorem box27489_12_gram22_run0_eq : (box27489_12_gram16_right.bind (run row27489Orientation.signs 30 0x926442979764967092709253954132109265657491749764607276419541967091746174976496702160762060949670762060946072967154717641)) = box27489_12_gram22_run0 := by decide +kernel

private theorem box27489_12_gram22_run : box27489_12_gram16_right.bind (run row27489Orientation.signs 30 0x926442979764967092709253954132109265657491749764607276419541967091746174976496702160762060949670762060946072967154717641) = box27489_12_gram22_run0 :=
  box27489_12_gram22_run0_eq

private def box27489_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram22_run0 0 0 0 7 (84774742793994) false).map Grid.toRows)
private def box27489_12_gram22_left : Option (Grid 12) := box27489_12_gram22_leftRows.map Grid.ofRows
private theorem box27489_12_gram22_left_eq : splitChild? row27489Orientation.signs box27489_12_gram22_run0 0 0 0 7 (84774742793994) false = box27489_12_gram22_left := by decide +kernel

private def box27489_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram22_run0 0 0 0 7 (84774742793994) true).map Grid.toRows)
private def box27489_12_gram22_right : Option (Grid 12) := box27489_12_gram22_rightRows.map Grid.ofRows
private theorem box27489_12_gram22_right_eq : splitChild? row27489Orientation.signs box27489_12_gram22_run0 0 0 0 7 (84774742793994) true = box27489_12_gram22_right := by decide +kernel

private def box27489_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram22_left.bind (run row27489Orientation.signs 32 0x71657694657461747693659363729762536195416321769096706370927032709760954021307620732073103210509770969076609465746174976491649064607250219670764021307620321060944071327021607310))).map Grid.toRows)
private def box27489_12_gram23_run0 : Option (Grid 12) := box27489_12_gram23_run0Rows.map Grid.ofRows
private theorem box27489_12_gram23_run0_eq : (box27489_12_gram22_left.bind (run row27489Orientation.signs 32 0x71657694657461747693659363729762536195416321769096706370927032709760954021307620732073103210509770969076609465746174976491649064607250219670764021307620321060944071327021607310)) = box27489_12_gram23_run0 := by decide +kernel

private def box27489_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram23_run0.bind (run row27489Orientation.signs 12 0x716576946574617476936593637297625361954163217690))).map Grid.toRows)
private def box27489_12_gram23_run32 : Option (Grid 12) := box27489_12_gram23_run32Rows.map Grid.ofRows
private theorem box27489_12_gram23_run32_eq : (box27489_12_gram23_run0.bind (run row27489Orientation.signs 12 0x716576946574617476936593637297625361954163217690)) = box27489_12_gram23_run32 := by decide +kernel

private theorem box27489_12_gram23_run : box27489_12_gram22_left.bind (run row27489Orientation.signs 44 0x71657694657461747693659363729762536195416321769096706370927032709760954021307620732073103210509770969076609465746174976491649064607250219670764021307620321060944071327021607310) = box27489_12_gram23_run32 :=
  run_from_eq row27489Orientation.signs 32 12 0x71657694657461747693659363729762536195416321769096706370927032709760954021307620732073103210509770969076609465746174976491649064607250219670764021307620321060944071327021607310 box27489_12_gram23_run0_eq (box27489_12_gram23_run32_eq)

def box27489_12_gram23 : Tree 12 := .close 44 0x71657694657461747693659363729762536195416321769096706370927032709760954021307620732073103210509770969076609465746174976491649064607250219670764021307620321060944071327021607310
private theorem box27489_12_gram23_checked : box27489_12_gram23.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram23_run (by decide +kernel)

private def box27489_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram22_right.bind (run row27489Orientation.signs 7 0x9674976497629670927076407620))).map Grid.toRows)
private def box27489_12_gram24_run0 : Option (Grid 12) := box27489_12_gram24_run0Rows.map Grid.ofRows
private theorem box27489_12_gram24_run0_eq : (box27489_12_gram22_right.bind (run row27489Orientation.signs 7 0x9674976497629670927076407620)) = box27489_12_gram24_run0 := by decide +kernel

private theorem box27489_12_gram24_run : box27489_12_gram22_right.bind (run row27489Orientation.signs 7 0x9674976497629670927076407620) = box27489_12_gram24_run0 :=
  box27489_12_gram24_run0_eq

def box27489_12_gram24 : Tree 12 := .close 7 0x9674976497629670927076407620
private theorem box27489_12_gram24_checked : box27489_12_gram24.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram22_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram24_run (by decide +kernel)

def box27489_12_gram22 : Tree 12 := .split 30 0x926442979764967092709253954132109265657491749764607276419541967091746174976496702160762060949670762060946072967154717641 0 7 (84774742793994) box27489_12_gram23 box27489_12_gram24
private theorem box27489_12_gram22_checked : box27489_12_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram22_run box27489_12_gram22_left_eq box27489_12_gram22_right_eq box27489_12_gram23_checked box27489_12_gram24_checked

def box27489_12_gram16 : Tree 12 := .split 0 0x0 1 7 (-93626610723154) box27489_12_gram17 box27489_12_gram22
private theorem box27489_12_gram16_checked : box27489_12_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram16_run box27489_12_gram16_left_eq box27489_12_gram16_right_eq box27489_12_gram17_checked box27489_12_gram22_checked

def box27489_12_gram12 : Tree 12 := .split 0 0x0 0 7 (65379215690815) box27489_12_gram13 box27489_12_gram16
private theorem box27489_12_gram12_checked : box27489_12_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram12_run box27489_12_gram12_left_eq box27489_12_gram12_right_eq box27489_12_gram13_checked box27489_12_gram16_checked

private def box27489_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram11_right.bind (run row27489Orientation.signs 32 0x762121303210326565745471536176417621213063953265957465747154635254713270731032106395639495746574715470629671547143717641954121606094917471549671547191707310))).map Grid.toRows)
private def box27489_12_gram25_run0 : Option (Grid 12) := box27489_12_gram25_run0Rows.map Grid.ofRows
private theorem box27489_12_gram25_run0_eq : (box27489_12_gram11_right.bind (run row27489Orientation.signs 32 0x762121303210326565745471536176417621213063953265957465747154635254713270731032106395639495746574715470629671547143717641954121606094917471549671547191707310)) = box27489_12_gram25_run0 := by decide +kernel

private def box27489_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram25_run0.bind (run row27489Orientation.signs 7 0x7621213032103265657454715361))).map Grid.toRows)
private def box27489_12_gram25_run32 : Option (Grid 12) := box27489_12_gram25_run32Rows.map Grid.ofRows
private theorem box27489_12_gram25_run32_eq : (box27489_12_gram25_run0.bind (run row27489Orientation.signs 7 0x7621213032103265657454715361)) = box27489_12_gram25_run32 := by decide +kernel

private theorem box27489_12_gram25_run : box27489_12_gram11_right.bind (run row27489Orientation.signs 39 0x762121303210326565745471536176417621213063953265957465747154635254713270731032106395639495746574715470629671547143717641954121606094917471549671547191707310) = box27489_12_gram25_run32 :=
  run_from_eq row27489Orientation.signs 32 7 0x762121303210326565745471536176417621213063953265957465747154635254713270731032106395639495746574715470629671547143717641954121606094917471549671547191707310 box27489_12_gram25_run0_eq (box27489_12_gram25_run32_eq)

def box27489_12_gram25 : Tree 12 := .close 39 0x762121303210326565745471536176417621213063953265957465747154635254713270731032106395639495746574715470629671547143717641954121606094917471549671547191707310
private theorem box27489_12_gram25_checked : box27489_12_gram25.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram25_run (by decide +kernel)

def box27489_12_gram11 : Tree 12 := .split 0 0x0 1 7 (-72635279650692) box27489_12_gram12 box27489_12_gram25
private theorem box27489_12_gram11_checked : box27489_12_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_12_gram11_run box27489_12_gram11_left_eq box27489_12_gram11_right_eq box27489_12_gram12_checked box27489_12_gram25_checked

private def box27489_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640))).map Grid.toRows)
private def box27489_12_gram26_run0 : Option (Grid 12) := box27489_12_gram26_run0Rows.map Grid.ofRows
private theorem box27489_12_gram26_run0_eq : (box27489_12_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640)) = box27489_12_gram26_run0 := by decide +kernel

private theorem box27489_12_gram26_run : box27489_12_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640) = box27489_12_gram26_run0 :=
  box27489_12_gram26_run0_eq

private def box27489_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram26_run0 0 0 1 7 (-72635279650692) false).map Grid.toRows)
private def box27489_12_gram26_left : Option (Grid 12) := box27489_12_gram26_leftRows.map Grid.ofRows
private theorem box27489_12_gram26_left_eq : splitChild? row27489Orientation.signs box27489_12_gram26_run0 0 0 1 7 (-72635279650692) false = box27489_12_gram26_left := by decide +kernel

private def box27489_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_12_gram26_run0 0 0 1 7 (-72635279650692) true).map Grid.toRows)
private def box27489_12_gram26_right : Option (Grid 12) := box27489_12_gram26_rightRows.map Grid.ofRows
private theorem box27489_12_gram26_right_eq : splitChild? row27489Orientation.signs box27489_12_gram26_run0 0 0 1 7 (-72635279650692) true = box27489_12_gram26_right := by decide +kernel

private def box27489_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram26_left.bind (run row27489Orientation.signs 9 0x906460729631967076407620639460949671))).map Grid.toRows)
private def box27489_12_gram27_run0 : Option (Grid 12) := box27489_12_gram27_run0Rows.map Grid.ofRows
private theorem box27489_12_gram27_run0_eq : (box27489_12_gram26_left.bind (run row27489Orientation.signs 9 0x906460729631967076407620639460949671)) = box27489_12_gram27_run0 := by decide +kernel

private theorem box27489_12_gram27_run : box27489_12_gram26_left.bind (run row27489Orientation.signs 9 0x906460729631967076407620639460949671) = box27489_12_gram27_run0 :=
  box27489_12_gram27_run0_eq

def box27489_12_gram27 : Tree 12 := .close 9 0x906460729631967076407620639460949671
private theorem box27489_12_gram27_checked : box27489_12_gram27.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27489_12_gram27_run (by decide +kernel)

private def box27489_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_12_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641))).map Grid.toRows)
private def box27489_12_gram28_run0 : Option (Grid 12) := box27489_12_gram28_run0Rows.map Grid.ofRows
private theorem box27489_12_gram28_run0_eq : (box27489_12_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641)) = box27489_12_gram28_run0 := by decide +kernel

private theorem box27489_12_gram28_run : box27489_12_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641) = box27489_12_gram28_run0 :=
  box27489_12_gram28_run0_eq

def box27489_12_gram28 : Tree 12 := .close 4 0x9064607296717641
private theorem box27489_12_gram28_checked : box27489_12_gram28.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27489_12_gram28_run (by decide +kernel)

def box27489_12_gram26 : Tree 12 := .split 7 0x4361631060727640609496717640 1 7 (-72635279650692) box27489_12_gram27 box27489_12_gram28
private theorem box27489_12_gram26_checked : box27489_12_gram26.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram10_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram26_run box27489_12_gram26_left_eq box27489_12_gram26_right_eq box27489_12_gram27_checked box27489_12_gram28_checked

def box27489_12_gram10 : Tree 12 := .split 1 0x9174 0 7 (104170269897173) box27489_12_gram11 box27489_12_gram26
private theorem box27489_12_gram10_checked : box27489_12_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_12_gram10_run box27489_12_gram10_left_eq box27489_12_gram10_right_eq box27489_12_gram11_checked box27489_12_gram26_checked

def box27489_12_gram0 : Tree 12 := .split 2 0x70944390 1 7 (-114617941795615) box27489_12_gram1 box27489_12_gram10
private theorem box27489_12_gram0_checked : box27489_12_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_12_start = true :=
  Tree.checkToFrom_split_eq box27489_12_gram0_run box27489_12_gram0_left_eq box27489_12_gram0_right_eq box27489_12_gram1_checked box27489_12_gram10_checked

def box27489_12 : CoherenceTree 12 := .box box27489_12_gram0

theorem box27489_12_checked : box27489_12.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27489_12_gram0)
    box27489_12_start_eq box27489_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
