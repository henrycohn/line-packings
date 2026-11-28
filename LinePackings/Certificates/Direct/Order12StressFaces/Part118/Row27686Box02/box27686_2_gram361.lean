module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram333_right.bind (run row27686Orientation.signs 4 0x3270703232707031))).map Grid.toRows)
private def box27686_2_gram361_run0 : Option (Grid 12) := box27686_2_gram361_run0Rows.map Grid.ofRows
private theorem box27686_2_gram361_run0_eq : (box27686_2_gram333_right.bind (run row27686Orientation.signs 4 0x3270703232707031)) = box27686_2_gram361_run0 := by decide +kernel

private theorem box27686_2_gram361_run : box27686_2_gram333_right.bind (run row27686Orientation.signs 4 0x3270703232707031) = box27686_2_gram361_run0 :=
  box27686_2_gram361_run0_eq

private def box27686_2_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram361_run0 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram361_left : Option (Grid 12) := box27686_2_gram361_leftRows.map Grid.ofRows
private theorem box27686_2_gram361_left_eq : splitChild? row27686Orientation.signs box27686_2_gram361_run0 0 0 1 10 (62096059921958) false = box27686_2_gram361_left := by decide +kernel

private def box27686_2_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram361_run0 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram361_right : Option (Grid 12) := box27686_2_gram361_rightRows.map Grid.ofRows
private theorem box27686_2_gram361_right_eq : splitChild? row27686Orientation.signs box27686_2_gram361_run0 0 0 1 10 (62096059921958) true = box27686_2_gram361_right := by decide +kernel

private def box27686_2_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram361_left.bind (run row27686Orientation.signs 10 0x2173213032102173321021733210217387a12130))).map Grid.toRows)
private def box27686_2_gram362_run0 : Option (Grid 12) := box27686_2_gram362_run0Rows.map Grid.ofRows
private theorem box27686_2_gram362_run0_eq : (box27686_2_gram361_left.bind (run row27686Orientation.signs 10 0x2173213032102173321021733210217387a12130)) = box27686_2_gram362_run0 := by decide +kernel

private theorem box27686_2_gram362_run : box27686_2_gram361_left.bind (run row27686Orientation.signs 10 0x2173213032102173321021733210217387a12130) = box27686_2_gram362_run0 :=
  box27686_2_gram362_run0_eq

private def box27686_2_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram362_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram362_left : Option (Grid 12) := box27686_2_gram362_leftRows.map Grid.ofRows
private theorem box27686_2_gram362_left_eq : splitChild? row27686Orientation.signs box27686_2_gram362_run0 0 0 3 7 (34518578818362) false = box27686_2_gram362_left := by decide +kernel

private def box27686_2_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram362_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram362_right : Option (Grid 12) := box27686_2_gram362_rightRows.map Grid.ofRows
private theorem box27686_2_gram362_right_eq : splitChild? row27686Orientation.signs box27686_2_gram362_run0 0 0 3 7 (34518578818362) true = box27686_2_gram362_right := by decide +kernel

private def box27686_2_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram362_left.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a18091903191802130981032107194917497838173217380737132703287a1918021309810321091749783217380737132703287a17031983021303210817321738073703287a1213032108173217321303210))).map Grid.toRows)
private def box27686_2_gram363_run0 : Option (Grid 12) := box27686_2_gram363_run0Rows.map Grid.ofRows
private theorem box27686_2_gram363_run0_eq : (box27686_2_gram362_left.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a18091903191802130981032107194917497838173217380737132703287a1918021309810321091749783217380737132703287a17031983021303210817321738073703287a1213032108173217321303210)) = box27686_2_gram363_run0 := by decide +kernel

private def box27686_2_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram363_run0.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a1809190319180213098103210719491749783))).map Grid.toRows)
private def box27686_2_gram363_run32 : Option (Grid 12) := box27686_2_gram363_run32Rows.map Grid.ofRows
private theorem box27686_2_gram363_run32_eq : (box27686_2_gram363_run0.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a1809190319180213098103210719491749783)) = box27686_2_gram363_run32 := by decide +kernel

private def box27686_2_gram363_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram363_run32.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a14391))).map Grid.toRows)
private def box27686_2_gram363_run64 : Option (Grid 12) := box27686_2_gram363_run64Rows.map Grid.ofRows
private theorem box27686_2_gram363_run64_eq : (box27686_2_gram363_run32.bind (run row27686Orientation.signs 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a14391)) = box27686_2_gram363_run64 := by decide +kernel

private theorem box27686_2_gram363_run : box27686_2_gram362_left.bind (run row27686Orientation.signs 96 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a18091903191802130981032107194917497838173217380737132703287a1918021309810321091749783217380737132703287a17031983021303210817321738073703287a1213032108173217321303210) = box27686_2_gram363_run64 :=
  run_from_eq row27686Orientation.signs 32 64 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a18091903191802130981032107194917497838173217380737132703287a1918021309810321091749783217380737132703287a17031983021303210817321738073703287a1213032108173217321303210 box27686_2_gram363_run0_eq (run_from_eq row27686Orientation.signs 32 32 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a1809190319180213098103210719491749783 box27686_2_gram363_run32_eq (box27686_2_gram363_run64_eq))

def box27686_2_gram363 : Tree 12 := .close 96 0xb263b243b482b3826372b36242818471437182718490213098103210b3986387428782b6718491749783b283867382738173217363727632713287a184a1439180914081a471973190318490918021309810321063b8b398719491749783817321738073765363727132703287a18091903191802130981032107194917497838173217380737132703287a1918021309810321091749783217380737132703287a17031983021303210817321738073703287a1213032108173217321303210
private theorem box27686_2_gram363_checked : box27686_2_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram363_run (by decide +kernel)

private def box27686_2_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram362_right.bind (run row27686Orientation.signs 18 0x81738073703287a132108173217321303210217387a12130321081732173213032102173))).map Grid.toRows)
private def box27686_2_gram364_run0 : Option (Grid 12) := box27686_2_gram364_run0Rows.map Grid.ofRows
private theorem box27686_2_gram364_run0_eq : (box27686_2_gram362_right.bind (run row27686Orientation.signs 18 0x81738073703287a132108173217321303210217387a12130321081732173213032102173)) = box27686_2_gram364_run0 := by decide +kernel

private theorem box27686_2_gram364_run : box27686_2_gram362_right.bind (run row27686Orientation.signs 18 0x81738073703287a132108173217321303210217387a12130321081732173213032102173) = box27686_2_gram364_run0 :=
  box27686_2_gram364_run0_eq

private def box27686_2_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram364_run0 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram364_left : Option (Grid 12) := box27686_2_gram364_leftRows.map Grid.ofRows
private theorem box27686_2_gram364_left_eq : splitChild? row27686Orientation.signs box27686_2_gram364_run0 0 0 1 7 (-38388397075799) false = box27686_2_gram364_left := by decide +kernel

private def box27686_2_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram364_run0 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram364_right : Option (Grid 12) := box27686_2_gram364_rightRows.map Grid.ofRows
private theorem box27686_2_gram364_right_eq : splitChild? row27686Orientation.signs box27686_2_gram364_run0 0 0 1 7 (-38388397075799) true = box27686_2_gram364_right := by decide +kernel

private def box27686_2_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram364_left.bind (run row27686Orientation.signs 29 0x983181909180981081a7a187809471849084917481749783807387a14081847187418490981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_2_gram365_run0 : Option (Grid 12) := box27686_2_gram365_run0Rows.map Grid.ofRows
private theorem box27686_2_gram365_run0_eq : (box27686_2_gram364_left.bind (run row27686Orientation.signs 29 0x983181909180981081a7a187809471849084917481749783807387a14081847187418490981084a7917497838173807387a1a471847170319830)) = box27686_2_gram365_run0 := by decide +kernel

private theorem box27686_2_gram365_run : box27686_2_gram364_left.bind (run row27686Orientation.signs 29 0x983181909180981081a7a187809471849084917481749783807387a14081847187418490981084a7917497838173807387a1a471847170319830) = box27686_2_gram365_run0 :=
  box27686_2_gram365_run0_eq

def box27686_2_gram365 : Tree 12 := .close 29 0x983181909180981081a7a187809471849084917481749783807387a14081847187418490981084a7917497838173807387a1a471847170319830
private theorem box27686_2_gram365_checked : box27686_2_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram365_run (by decide +kernel)

private def box27686_2_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram364_right.bind (run row27686Orientation.signs 28 0x21306120321063726072703221303210765363722130321076536372213032102173765321306320321081732173607287a175a170312130))).map Grid.toRows)
private def box27686_2_gram366_run0 : Option (Grid 12) := box27686_2_gram366_run0Rows.map Grid.ofRows
private theorem box27686_2_gram366_run0_eq : (box27686_2_gram364_right.bind (run row27686Orientation.signs 28 0x21306120321063726072703221303210765363722130321076536372213032102173765321306320321081732173607287a175a170312130)) = box27686_2_gram366_run0 := by decide +kernel

private theorem box27686_2_gram366_run : box27686_2_gram364_right.bind (run row27686Orientation.signs 28 0x21306120321063726072703221303210765363722130321076536372213032102173765321306320321081732173607287a175a170312130) = box27686_2_gram366_run0 :=
  box27686_2_gram366_run0_eq

private def box27686_2_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram366_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram366_left : Option (Grid 12) := box27686_2_gram366_leftRows.map Grid.ofRows
private theorem box27686_2_gram366_left_eq : splitChild? row27686Orientation.signs box27686_2_gram366_run0 0 0 1 10 (38388397075799) false = box27686_2_gram366_left := by decide +kernel

private def box27686_2_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram366_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram366_right : Option (Grid 12) := box27686_2_gram366_rightRows.map Grid.ofRows
private theorem box27686_2_gram366_right_eq : splitChild? row27686Orientation.signs box27686_2_gram366_run0 0 0 1 10 (38388397075799) true = box27686_2_gram366_right := by decide +kernel

private def box27686_2_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram366_left.bind (run row27686Orientation.signs 22 0x82b6b2767632b7816387b794b1849783b1838673763263718490984084a7618782738073765387a175a1a471))).map Grid.toRows)
private def box27686_2_gram367_run0 : Option (Grid 12) := box27686_2_gram367_run0Rows.map Grid.ofRows
private theorem box27686_2_gram367_run0_eq : (box27686_2_gram366_left.bind (run row27686Orientation.signs 22 0x82b6b2767632b7816387b794b1849783b1838673763263718490984084a7618782738073765387a175a1a471)) = box27686_2_gram367_run0 := by decide +kernel

private theorem box27686_2_gram367_run : box27686_2_gram366_left.bind (run row27686Orientation.signs 22 0x82b6b2767632b7816387b794b1849783b1838673763263718490984084a7618782738073765387a175a1a471) = box27686_2_gram367_run0 :=
  box27686_2_gram367_run0_eq

def box27686_2_gram367 : Tree 12 := .close 22 0x82b6b2767632b7816387b794b1849783b1838673763263718490984084a7618782738073765387a175a1a471
private theorem box27686_2_gram367_checked : box27686_2_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram366_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram367_run (by decide +kernel)

private def box27686_2_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram366_right.bind (run row27686Orientation.signs 29 0x65325261638761876175763263a863526152a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271))).map Grid.toRows)
private def box27686_2_gram368_run0 : Option (Grid 12) := box27686_2_gram368_run0Rows.map Grid.ofRows
private theorem box27686_2_gram368_run0_eq : (box27686_2_gram366_right.bind (run row27686Orientation.signs 29 0x65325261638761876175763263a863526152a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271)) = box27686_2_gram368_run0 := by decide +kernel

private theorem box27686_2_gram368_run : box27686_2_gram366_right.bind (run row27686Orientation.signs 29 0x65325261638761876175763263a863526152a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271) = box27686_2_gram368_run0 :=
  box27686_2_gram368_run0_eq

def box27686_2_gram368 : Tree 12 := .close 29 0x65325261638761876175763263a863526152a6218621612086a561a5a685857352738672607285a185715371a6218273765387a175a1a371a271
private theorem box27686_2_gram368_checked : box27686_2_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram366_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram368_run (by decide +kernel)

def box27686_2_gram366 : Tree 12 := .split 28 0x21306120321063726072703221303210765363722130321076536372213032102173765321306320321081732173607287a175a170312130 1 10 (38388397075799) box27686_2_gram367 box27686_2_gram368
private theorem box27686_2_gram366_checked : box27686_2_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram364_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram366_run box27686_2_gram366_left_eq box27686_2_gram366_right_eq box27686_2_gram367_checked box27686_2_gram368_checked

def box27686_2_gram364 : Tree 12 := .split 18 0x81738073703287a132108173217321303210217387a12130321081732173213032102173 1 7 (-38388397075799) box27686_2_gram365 box27686_2_gram366
private theorem box27686_2_gram364_checked : box27686_2_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram364_run box27686_2_gram364_left_eq box27686_2_gram364_right_eq box27686_2_gram365_checked box27686_2_gram366_checked

def box27686_2_gram362 : Tree 12 := .split 10 0x2173213032102173321021733210217387a12130 3 7 (34518578818362) box27686_2_gram363 box27686_2_gram364
private theorem box27686_2_gram362_checked : box27686_2_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram361_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram362_run box27686_2_gram362_left_eq box27686_2_gram362_right_eq box27686_2_gram363_checked box27686_2_gram364_checked

private def box27686_2_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram361_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_2_gram369_run0 : Option (Grid 12) := box27686_2_gram369_run0Rows.map Grid.ofRows
private theorem box27686_2_gram369_run0_eq : (box27686_2_gram361_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_2_gram369_run0 := by decide +kernel

private theorem box27686_2_gram369_run : box27686_2_gram361_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_2_gram369_run0 :=
  box27686_2_gram369_run0_eq

private def box27686_2_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram369_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram369_left : Option (Grid 12) := box27686_2_gram369_leftRows.map Grid.ofRows
private theorem box27686_2_gram369_left_eq : splitChild? row27686Orientation.signs box27686_2_gram369_run0 0 0 3 7 (34518578818362) false = box27686_2_gram369_left := by decide +kernel

private def box27686_2_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram369_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram369_right : Option (Grid 12) := box27686_2_gram369_rightRows.map Grid.ofRows
private theorem box27686_2_gram369_right_eq : splitChild? row27686Orientation.signs box27686_2_gram369_run0 0 0 3 7 (34518578818362) true = box27686_2_gram369_right := by decide +kernel

private def box27686_2_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram369_left.bind (run row27686Orientation.signs 17 0x21737132703275a12130321021732130321021732130321021732130321021732130))).map Grid.toRows)
private def box27686_2_gram370_run0 : Option (Grid 12) := box27686_2_gram370_run0Rows.map Grid.ofRows
private theorem box27686_2_gram370_run0_eq : (box27686_2_gram369_left.bind (run row27686Orientation.signs 17 0x21737132703275a12130321021732130321021732130321021732130321021732130)) = box27686_2_gram370_run0 := by decide +kernel

private theorem box27686_2_gram370_run : box27686_2_gram369_left.bind (run row27686Orientation.signs 17 0x21737132703275a12130321021732130321021732130321021732130321021732130) = box27686_2_gram370_run0 :=
  box27686_2_gram370_run0_eq

private def box27686_2_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram370_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram370_left : Option (Grid 12) := box27686_2_gram370_leftRows.map Grid.ofRows
private theorem box27686_2_gram370_left_eq : splitChild? row27686Orientation.signs box27686_2_gram370_run0 0 0 1 10 (85803722768117) false = box27686_2_gram370_left := by decide +kernel

private def box27686_2_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram370_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram370_right : Option (Grid 12) := box27686_2_gram370_rightRows.map Grid.ofRows
private theorem box27686_2_gram370_right_eq : splitChild? row27686Orientation.signs box27686_2_gram370_run0 0 0 1 10 (85803722768117) true = box27686_2_gram370_right := by decide +kernel

private def box27686_2_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram370_left.bind (run row27686Orientation.signs 32 0x715353626387763263b996b8b398981091749783981091749783807387a18621981086a591749783827381738073a65376536352615287a1983052738173807387a185a175a18571a371537181736372713287a175a1703121303210))).map Grid.toRows)
private def box27686_2_gram371_run0 : Option (Grid 12) := box27686_2_gram371_run0Rows.map Grid.ofRows
private theorem box27686_2_gram371_run0_eq : (box27686_2_gram370_left.bind (run row27686Orientation.signs 32 0x715353626387763263b996b8b398981091749783981091749783807387a18621981086a591749783827381738073a65376536352615287a1983052738173807387a185a175a18571a371537181736372713287a175a1703121303210)) = box27686_2_gram371_run0 := by decide +kernel

private def box27686_2_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram371_run0.bind (run row27686Orientation.signs 14 0x715353626387763263b996b8b3989810917497839810917497838073))).map Grid.toRows)
private def box27686_2_gram371_run32 : Option (Grid 12) := box27686_2_gram371_run32Rows.map Grid.ofRows
private theorem box27686_2_gram371_run32_eq : (box27686_2_gram371_run0.bind (run row27686Orientation.signs 14 0x715353626387763263b996b8b3989810917497839810917497838073)) = box27686_2_gram371_run32 := by decide +kernel

private theorem box27686_2_gram371_run : box27686_2_gram370_left.bind (run row27686Orientation.signs 46 0x715353626387763263b996b8b398981091749783981091749783807387a18621981086a591749783827381738073a65376536352615287a1983052738173807387a185a175a18571a371537181736372713287a175a1703121303210) = box27686_2_gram371_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x715353626387763263b996b8b398981091749783981091749783807387a18621981086a591749783827381738073a65376536352615287a1983052738173807387a185a175a18571a371537181736372713287a175a1703121303210 box27686_2_gram371_run0_eq (box27686_2_gram371_run32_eq)

def box27686_2_gram371 : Tree 12 := .close 46 0x715353626387763263b996b8b398981091749783981091749783807387a18621981086a591749783827381738073a65376536352615287a1983052738173807387a185a175a18571a371537181736372713287a175a1703121303210
private theorem box27686_2_gram371_checked : box27686_2_gram371.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram370_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram371_run (by decide +kernel)

private def box27686_2_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram370_right.bind (run row27686Orientation.signs 32 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621862161a5817387a1a62161a58273817387a1a62161a5817387a1a62161a58173a653635287a1a3715371a273527381736372713287a175a1a371537121303210))).map Grid.toRows)
private def box27686_2_gram372_run0 : Option (Grid 12) := box27686_2_gram372_run0Rows.map Grid.ofRows
private theorem box27686_2_gram372_run0_eq : (box27686_2_gram370_right.bind (run row27686Orientation.signs 32 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621862161a5817387a1a62161a58273817387a1a62161a5817387a1a62161a58173a653635287a1a3715371a273527381736372713287a175a1a371537121303210)) = box27686_2_gram372_run0 := by decide +kernel

private def box27686_2_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram372_run0.bind (run row27686Orientation.signs 32 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621))).map Grid.toRows)
private def box27686_2_gram372_run32 : Option (Grid 12) := box27686_2_gram372_run32Rows.map Grid.ofRows
private theorem box27686_2_gram372_run32_eq : (box27686_2_gram372_run0.bind (run row27686Orientation.signs 32 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621)) = box27686_2_gram372_run32 := by decide +kernel

private def box27686_2_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram372_run32.bind (run row27686Orientation.signs 10 0x8162813282a1826121303210218661a5a2738273))).map Grid.toRows)
private def box27686_2_gram372_run64 : Option (Grid 12) := box27686_2_gram372_run64Rows.map Grid.ofRows
private theorem box27686_2_gram372_run64_eq : (box27686_2_gram372_run32.bind (run row27686Orientation.signs 10 0x8162813282a1826121303210218661a5a2738273)) = box27686_2_gram372_run64 := by decide +kernel

private theorem box27686_2_gram372_run : box27686_2_gram370_right.bind (run row27686Orientation.signs 74 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621862161a5817387a1a62161a58273817387a1a62161a5817387a1a62161a58173a653635287a1a3715371a273527381736372713287a175a1a371537121303210) = box27686_2_gram372_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621862161a5817387a1a62161a58273817387a1a62161a5817387a1a62161a58173a653635287a1a3715371a273527381736372713287a175a1a371537121303210 box27686_2_gram372_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621 box27686_2_gram372_run32_eq (box27686_2_gram372_run64_eq))

def box27686_2_gram372 : Tree 12 := .close 74 0x8162813282a1826121303210218661a5a27382738173a382873287a18261a621862161a5a27382738173a382873287a18261a621a32161a5a2738173a382873287a18261a62161a5a2738173873287a18261a621862161a5817387a1a62161a58273817387a1a62161a5817387a1a62161a58173a653635287a1a3715371a273527381736372713287a175a1a371537121303210
private theorem box27686_2_gram372_checked : box27686_2_gram372.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram370_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram372_run (by decide +kernel)

def box27686_2_gram370 : Tree 12 := .split 17 0x21737132703275a12130321021732130321021732130321021732130321021732130 1 10 (85803722768117) box27686_2_gram371 box27686_2_gram372
private theorem box27686_2_gram370_checked : box27686_2_gram370.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram369_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram370_run box27686_2_gram370_left_eq box27686_2_gram370_right_eq box27686_2_gram371_checked box27686_2_gram372_checked

private def box27686_2_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram369_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_2_gram373_run0 : Option (Grid 12) := box27686_2_gram373_run0Rows.map Grid.ofRows
private theorem box27686_2_gram373_run0_eq : (box27686_2_gram369_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173)) = box27686_2_gram373_run0 := by decide +kernel

private theorem box27686_2_gram373_run : box27686_2_gram369_right.bind (run row27686Orientation.signs 10 0x2173213032102173213032102173213032102173) = box27686_2_gram373_run0 :=
  box27686_2_gram373_run0_eq

private def box27686_2_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram373_run0 0 0 1 7 (-38388397075799) false).map Grid.toRows)
private def box27686_2_gram373_left : Option (Grid 12) := box27686_2_gram373_leftRows.map Grid.ofRows
private theorem box27686_2_gram373_left_eq : splitChild? row27686Orientation.signs box27686_2_gram373_run0 0 0 1 7 (-38388397075799) false = box27686_2_gram373_left := by decide +kernel

private def box27686_2_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram373_run0 0 0 1 7 (-38388397075799) true).map Grid.toRows)
private def box27686_2_gram373_right : Option (Grid 12) := box27686_2_gram373_rightRows.map Grid.ofRows
private theorem box27686_2_gram373_right_eq : splitChild? row27686Orientation.signs box27686_2_gram373_run0 0 0 1 7 (-38388397075799) true = box27686_2_gram373_right := by decide +kernel

private def box27686_2_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram373_left.bind (run row27686Orientation.signs 7 0x2130321021738471703121303210))).map Grid.toRows)
private def box27686_2_gram374_run0 : Option (Grid 12) := box27686_2_gram374_run0Rows.map Grid.ofRows
private theorem box27686_2_gram374_run0_eq : (box27686_2_gram373_left.bind (run row27686Orientation.signs 7 0x2130321021738471703121303210)) = box27686_2_gram374_run0 := by decide +kernel

private theorem box27686_2_gram374_run : box27686_2_gram373_left.bind (run row27686Orientation.signs 7 0x2130321021738471703121303210) = box27686_2_gram374_run0 :=
  box27686_2_gram374_run0_eq

private def box27686_2_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram374_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram374_left : Option (Grid 12) := box27686_2_gram374_leftRows.map Grid.ofRows
private theorem box27686_2_gram374_left_eq : splitChild? row27686Orientation.signs box27686_2_gram374_run0 0 0 1 10 (85803722768117) false = box27686_2_gram374_left := by decide +kernel

private def box27686_2_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram374_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram374_right : Option (Grid 12) := box27686_2_gram374_rightRows.map Grid.ofRows
private theorem box27686_2_gram374_right_eq : splitChild? row27686Orientation.signs box27686_2_gram374_run0 0 0 1 10 (85803722768117) true = box27686_2_gram374_right := by decide +kernel

private def box27686_2_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram374_left.bind (run row27686Orientation.signs 32 0x91a8a974987491748174978387a1a981a481a471847187419731849098107194a974917481939783917387a140819031849091809810917497838173807387a184a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_2_gram375_run0 : Option (Grid 12) := box27686_2_gram375_run0Rows.map Grid.ofRows
private theorem box27686_2_gram375_run0_eq : (box27686_2_gram374_left.bind (run row27686Orientation.signs 32 0x91a8a974987491748174978387a1a981a481a471847187419731849098107194a974917481939783917387a140819031849091809810917497838173807387a184a1984084a78173807387a1a471)) = box27686_2_gram375_run0 := by decide +kernel

private def box27686_2_gram375_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram375_run0.bind (run row27686Orientation.signs 7 0x91a8a974987491748174978387a1))).map Grid.toRows)
private def box27686_2_gram375_run32 : Option (Grid 12) := box27686_2_gram375_run32Rows.map Grid.ofRows
private theorem box27686_2_gram375_run32_eq : (box27686_2_gram375_run0.bind (run row27686Orientation.signs 7 0x91a8a974987491748174978387a1)) = box27686_2_gram375_run32 := by decide +kernel

private theorem box27686_2_gram375_run : box27686_2_gram374_left.bind (run row27686Orientation.signs 39 0x91a8a974987491748174978387a1a981a481a471847187419731849098107194a974917481939783917387a140819031849091809810917497838173807387a184a1984084a78173807387a1a471) = box27686_2_gram375_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x91a8a974987491748174978387a1a981a481a471847187419731849098107194a974917481939783917387a140819031849091809810917497838173807387a184a1984084a78173807387a1a471 box27686_2_gram375_run0_eq (box27686_2_gram375_run32_eq)

def box27686_2_gram375 : Tree 12 := .close 39 0x91a8a974987491748174978387a1a981a481a471847187419731849098107194a974917481939783917387a140819031849091809810917497838173807387a184a1984084a78173807387a1a471
private theorem box27686_2_gram375_checked : box27686_2_gram375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram374_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram375_run (by decide +kernel)

private def box27686_2_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram374_right.bind (run row27686Orientation.signs 29 0x9783817387a19871973191749783817387a19871973191749783817387a19840914084934031984084738173807387a1437143a775a1a471a371))).map Grid.toRows)
private def box27686_2_gram376_run0 : Option (Grid 12) := box27686_2_gram376_run0Rows.map Grid.ofRows
private theorem box27686_2_gram376_run0_eq : (box27686_2_gram374_right.bind (run row27686Orientation.signs 29 0x9783817387a19871973191749783817387a19871973191749783817387a19840914084934031984084738173807387a1437143a775a1a471a371)) = box27686_2_gram376_run0 := by decide +kernel

private theorem box27686_2_gram376_run : box27686_2_gram374_right.bind (run row27686Orientation.signs 29 0x9783817387a19871973191749783817387a19871973191749783817387a19840914084934031984084738173807387a1437143a775a1a471a371) = box27686_2_gram376_run0 :=
  box27686_2_gram376_run0_eq

private def box27686_2_gram376_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram376_run0 0 0 3 7 (46648825831258) false).map Grid.toRows)
private def box27686_2_gram376_left : Option (Grid 12) := box27686_2_gram376_leftRows.map Grid.ofRows
private theorem box27686_2_gram376_left_eq : splitChild? row27686Orientation.signs box27686_2_gram376_run0 0 0 3 7 (46648825831258) false = box27686_2_gram376_left := by decide +kernel

private def box27686_2_gram376_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram376_run0 0 0 3 7 (46648825831258) true).map Grid.toRows)
private def box27686_2_gram376_right : Option (Grid 12) := box27686_2_gram376_rightRows.map Grid.ofRows
private theorem box27686_2_gram376_right_eq : splitChild? row27686Orientation.signs box27686_2_gram376_run0 0 0 3 7 (46648825831258) true = box27686_2_gram376_right := by decide +kernel

private def box27686_2_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram376_left.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a6537653635287a184a180918741849021309810321091749783847352738173217380736372703287a1809190314031213032109174978391738173217387a1a37153714371))).map Grid.toRows)
private def box27686_2_gram377_run0 : Option (Grid 12) := box27686_2_gram377_run0Rows.map Grid.ofRows
private theorem box27686_2_gram377_run0_eq : (box27686_2_gram376_left.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a6537653635287a184a180918741849021309810321091749783847352738173217380736372703287a1809190314031213032109174978391738173217387a1a37153714371)) = box27686_2_gram377_run0 := by decide +kernel

private def box27686_2_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram377_run0.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a65376536352))).map Grid.toRows)
private def box27686_2_gram377_run32 : Option (Grid 12) := box27686_2_gram377_run32Rows.map Grid.ofRows
private theorem box27686_2_gram377_run32_eq : (box27686_2_gram377_run0.bind (run row27686Orientation.signs 32 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a65376536352)) = box27686_2_gram377_run32 := by decide +kernel

private def box27686_2_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram377_run32.bind (run row27686Orientation.signs 4 0x61a996b8a6858675))).map Grid.toRows)
private def box27686_2_gram377_run64 : Option (Grid 12) := box27686_2_gram377_run64Rows.map Grid.ofRows
private theorem box27686_2_gram377_run64_eq : (box27686_2_gram377_run32.bind (run row27686Orientation.signs 4 0x61a996b8a6858675)) = box27686_2_gram377_run64 := by decide +kernel

private theorem box27686_2_gram377_run : box27686_2_gram376_left.bind (run row27686Orientation.signs 68 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a6537653635287a184a180918741849021309810321091749783847352738173217380736372703287a1809190314031213032109174978391738173217387a1a37153714371) = box27686_2_gram377_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a6537653635287a184a180918741849021309810321091749783847352738173217380736372703287a1809190314031213032109174978391738173217387a1a37153714371 box27686_2_gram377_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a65376536352 box27686_2_gram377_run32_eq (box27686_2_gram377_run64_eq))

def box27686_2_gram377 : Tree 12 := .close 68 0x61a996b8a68586756175a97491749783a67386738573763287a1a981a4818741973184909810321063b996b8b39886a561a5a9749174819397838573917321738073a6537653635287a184a180918741849021309810321091749783847352738173217380736372703287a1809190314031213032109174978391738173217387a1a37153714371
private theorem box27686_2_gram377_checked : box27686_2_gram377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram376_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram377_run (by decide +kernel)

private def box27686_2_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram376_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b7815371874184903210b398b198903198109174b1938193978391732173807387a184a18091a481b398b7949174819397838473917387a1403198109174849397838173807343717031))).map Grid.toRows)
private def box27686_2_gram378_run0 : Option (Grid 12) := box27686_2_gram378_run0Rows.map Grid.ofRows
private theorem box27686_2_gram378_run0_eq : (box27686_2_gram376_right.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b7815371874184903210b398b198903198109174b1938193978391732173807387a184a18091a481b398b7949174819397838473917387a1403198109174849397838173807343717031)) = box27686_2_gram378_run0 := by decide +kernel

private def box27686_2_gram378_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram378_run0.bind (run row27686Orientation.signs 10 0x52b6b573b2735273b753b7815371874184903210))).map Grid.toRows)
private def box27686_2_gram378_run32 : Option (Grid 12) := box27686_2_gram378_run32Rows.map Grid.ofRows
private theorem box27686_2_gram378_run32_eq : (box27686_2_gram378_run0.bind (run row27686Orientation.signs 10 0x52b6b573b2735273b753b7815371874184903210)) = box27686_2_gram378_run32 := by decide +kernel

private theorem box27686_2_gram378_run : box27686_2_gram376_right.bind (run row27686Orientation.signs 42 0x52b6b573b2735273b753b7815371874184903210b398b198903198109174b1938193978391732173807387a184a18091a481b398b7949174819397838473917387a1403198109174849397838173807343717031) = box27686_2_gram378_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b573b2735273b753b7815371874184903210b398b198903198109174b1938193978391732173807387a184a18091a481b398b7949174819397838473917387a1403198109174849397838173807343717031 box27686_2_gram378_run0_eq (box27686_2_gram378_run32_eq)

def box27686_2_gram378 : Tree 12 := .close 42 0x52b6b573b2735273b753b7815371874184903210b398b198903198109174b1938193978391732173807387a184a18091a481b398b7949174819397838473917387a1403198109174849397838173807343717031
private theorem box27686_2_gram378_checked : box27686_2_gram378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram376_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram378_run (by decide +kernel)

def box27686_2_gram376 : Tree 12 := .split 29 0x9783817387a19871973191749783817387a19871973191749783817387a19840914084934031984084738173807387a1437143a775a1a471a371 3 7 (46648825831258) box27686_2_gram377 box27686_2_gram378
private theorem box27686_2_gram376_checked : box27686_2_gram376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram374_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram376_run box27686_2_gram376_left_eq box27686_2_gram376_right_eq box27686_2_gram377_checked box27686_2_gram378_checked

def box27686_2_gram374 : Tree 12 := .split 7 0x2130321021738471703121303210 1 10 (85803722768117) box27686_2_gram375 box27686_2_gram376
private theorem box27686_2_gram374_checked : box27686_2_gram374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram373_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram374_run box27686_2_gram374_left_eq box27686_2_gram374_right_eq box27686_2_gram375_checked box27686_2_gram376_checked

private def box27686_2_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram373_right.bind (run row27686Orientation.signs 17 0x213032108173637221303210217387a15371213032108173217387a175a121303210))).map Grid.toRows)
private def box27686_2_gram379_run0 : Option (Grid 12) := box27686_2_gram379_run0Rows.map Grid.ofRows
private theorem box27686_2_gram379_run0_eq : (box27686_2_gram373_right.bind (run row27686Orientation.signs 17 0x213032108173637221303210217387a15371213032108173217387a175a121303210)) = box27686_2_gram379_run0 := by decide +kernel

private theorem box27686_2_gram379_run : box27686_2_gram373_right.bind (run row27686Orientation.signs 17 0x213032108173637221303210217387a15371213032108173217387a175a121303210) = box27686_2_gram379_run0 :=
  box27686_2_gram379_run0_eq

private def box27686_2_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram379_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram379_left : Option (Grid 12) := box27686_2_gram379_leftRows.map Grid.ofRows
private theorem box27686_2_gram379_left_eq : splitChild? row27686Orientation.signs box27686_2_gram379_run0 0 0 1 10 (85803722768117) false = box27686_2_gram379_left := by decide +kernel

private def box27686_2_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram379_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram379_right : Option (Grid 12) := box27686_2_gram379_rightRows.map Grid.ofRows
private theorem box27686_2_gram379_right_eq : splitChild? row27686Orientation.signs box27686_2_gram379_run0 0 0 1 10 (85803722768117) true = box27686_2_gram379_right := by decide +kernel

private def box27686_2_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram379_left.bind (run row27686Orientation.signs 30 0x76836372763287a17681632163a861a5a6858573817387a18571a621862186a561a5857382738173a653635287a153715273817387a175a1a371a271))).map Grid.toRows)
private def box27686_2_gram380_run0 : Option (Grid 12) := box27686_2_gram380_run0Rows.map Grid.ofRows
private theorem box27686_2_gram380_run0_eq : (box27686_2_gram379_left.bind (run row27686Orientation.signs 30 0x76836372763287a17681632163a861a5a6858573817387a18571a621862186a561a5857382738173a653635287a153715273817387a175a1a371a271)) = box27686_2_gram380_run0 := by decide +kernel

private theorem box27686_2_gram380_run : box27686_2_gram379_left.bind (run row27686Orientation.signs 30 0x76836372763287a17681632163a861a5a6858573817387a18571a621862186a561a5857382738173a653635287a153715273817387a175a1a371a271) = box27686_2_gram380_run0 :=
  box27686_2_gram380_run0_eq

def box27686_2_gram380 : Tree 12 := .close 30 0x76836372763287a17681632163a861a5a6858573817387a18571a621862186a561a5857382738173a653635287a153715273817387a175a1a371a271
private theorem box27686_2_gram380_checked : box27686_2_gram380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram379_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram380_run (by decide +kernel)

private def box27686_2_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram379_right.bind (run row27686Orientation.signs 22 0x218661a561828261a621862161a5827387a1a62161a58173a653635287a153715273817387a175a1a371a271))).map Grid.toRows)
private def box27686_2_gram381_run0 : Option (Grid 12) := box27686_2_gram381_run0Rows.map Grid.ofRows
private theorem box27686_2_gram381_run0_eq : (box27686_2_gram379_right.bind (run row27686Orientation.signs 22 0x218661a561828261a621862161a5827387a1a62161a58173a653635287a153715273817387a175a1a371a271)) = box27686_2_gram381_run0 := by decide +kernel

private theorem box27686_2_gram381_run : box27686_2_gram379_right.bind (run row27686Orientation.signs 22 0x218661a561828261a621862161a5827387a1a62161a58173a653635287a153715273817387a175a1a371a271) = box27686_2_gram381_run0 :=
  box27686_2_gram381_run0_eq

def box27686_2_gram381 : Tree 12 := .close 22 0x218661a561828261a621862161a5827387a1a62161a58173a653635287a153715273817387a175a1a371a271
private theorem box27686_2_gram381_checked : box27686_2_gram381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram379_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram381_run (by decide +kernel)

def box27686_2_gram379 : Tree 12 := .split 17 0x213032108173637221303210217387a15371213032108173217387a175a121303210 1 10 (85803722768117) box27686_2_gram380 box27686_2_gram381
private theorem box27686_2_gram379_checked : box27686_2_gram379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram373_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram379_run box27686_2_gram379_left_eq box27686_2_gram379_right_eq box27686_2_gram380_checked box27686_2_gram381_checked

def box27686_2_gram373 : Tree 12 := .split 10 0x2173213032102173213032102173213032102173 1 7 (-38388397075799) box27686_2_gram374 box27686_2_gram379
private theorem box27686_2_gram373_checked : box27686_2_gram373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram369_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram373_run box27686_2_gram373_left_eq box27686_2_gram373_right_eq box27686_2_gram374_checked box27686_2_gram379_checked

def box27686_2_gram369 : Tree 12 := .split 2 0xa273a371 3 7 (34518578818362) box27686_2_gram370 box27686_2_gram373
private theorem box27686_2_gram369_checked : box27686_2_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram361_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram369_run box27686_2_gram369_left_eq box27686_2_gram369_right_eq box27686_2_gram370_checked box27686_2_gram373_checked

def box27686_2_gram361 : Tree 12 := .split 4 0x3270703232707031 1 10 (62096059921958) box27686_2_gram362 box27686_2_gram369
theorem box27686_2_gram361_checked : box27686_2_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram361_run box27686_2_gram361_left_eq box27686_2_gram361_right_eq box27686_2_gram362_checked box27686_2_gram369_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
