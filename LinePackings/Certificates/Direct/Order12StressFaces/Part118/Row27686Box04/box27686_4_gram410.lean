module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_4_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram409_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_4_gram410_run0 : Option (Grid 12) := box27686_4_gram410_run0Rows.map Grid.ofRows
private theorem box27686_4_gram410_run0_eq : (box27686_4_gram409_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_4_gram410_run0 := by decide +kernel

private theorem box27686_4_gram410_run : box27686_4_gram409_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_4_gram410_run0 :=
  box27686_4_gram410_run0_eq

private def box27686_4_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram410_run0 0 0 3 7 (35262457621391) false).map Grid.toRows)
private def box27686_4_gram410_left : Option (Grid 12) := box27686_4_gram410_leftRows.map Grid.ofRows
private theorem box27686_4_gram410_left_eq : splitChild? row27686Orientation.signs box27686_4_gram410_run0 0 0 3 7 (35262457621391) false = box27686_4_gram410_left := by decide +kernel

private def box27686_4_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram410_run0 0 0 3 7 (35262457621391) true).map Grid.toRows)
private def box27686_4_gram410_right : Option (Grid 12) := box27686_4_gram410_rightRows.map Grid.ofRows
private theorem box27686_4_gram410_right_eq : splitChild? row27686Orientation.signs box27686_4_gram410_run0 0 0 3 7 (35262457621391) true = box27686_4_gram410_right := by decide +kernel

private def box27686_4_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram410_left.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a17031213098103210917497838173217380737132703287a1983021303210817321738073703287a18471213032108173217387a1213032108173217370313270))).map Grid.toRows)
private def box27686_4_gram411_run0 : Option (Grid 12) := box27686_4_gram411_run0Rows.map Grid.ofRows
private theorem box27686_4_gram411_run0_eq : (box27686_4_gram410_left.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a17031213098103210917497838173217380737132703287a1983021303210817321738073703287a18471213032108173217387a1213032108173217370313270)) = box27686_4_gram411_run0 := by decide +kernel

private def box27686_4_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram411_run0.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a1))).map Grid.toRows)
private def box27686_4_gram411_run32 : Option (Grid 12) := box27686_4_gram411_run32Rows.map Grid.ofRows
private theorem box27686_4_gram411_run32_eq : (box27686_4_gram411_run0.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a1)) = box27686_4_gram411_run32 := by decide +kernel

private def box27686_4_gram411_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram411_run32.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a18091903140319180213098103210438771949174978381732173))).map Grid.toRows)
private def box27686_4_gram411_run64 : Option (Grid 12) := box27686_4_gram411_run64Rows.map Grid.ofRows
private theorem box27686_4_gram411_run64_eq : (box27686_4_gram411_run32.bind (run row27686Orientation.signs 32 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a18091903140319180213098103210438771949174978381732173)) = box27686_4_gram411_run64 := by decide +kernel

private def box27686_4_gram411_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram411_run64.bind (run row27686Orientation.signs 31 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471))).map Grid.toRows)
private def box27686_4_gram411_run96 : Option (Grid 12) := box27686_4_gram411_run96Rows.map Grid.ofRows
private theorem box27686_4_gram411_run96_eq : (box27686_4_gram411_run64.bind (run row27686Orientation.signs 31 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471)) = box27686_4_gram411_run96 := by decide +kernel

private theorem box27686_4_gram411_run : box27686_4_gram410_left.bind (run row27686Orientation.signs 127 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a17031213098103210917497838173217380737132703287a1983021303210817321738073703287a18471213032108173217387a1213032108173217370313270) = box27686_4_gram411_run96 :=
  run_from_eq row27686Orientation.signs 32 95 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a17031213098103210917497838173217380737132703287a1983021303210817321738073703287a18471213032108173217387a1213032108173217370313270 box27686_4_gram411_run0_eq (run_from_eq row27686Orientation.signs 32 63 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a1 box27686_4_gram411_run32_eq (run_from_eq row27686Orientation.signs 32 31 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a18091903140319180213098103210438771949174978381732173 box27686_4_gram411_run64_eq (box27686_4_gram411_run96_eq)))

def box27686_4_gram411 : Tree 12 := .close 127 0x31203287218782b68673b2736372763287a1b781321063b996b8b398b198b7947194b1849174b1939783b2838273817321738672713287a184a18491a471973184909180213098103210b3987194917497838273817321738073765363727132703287a180919031403191802130981032104387719491749783817321738073713287a175a143918091849091802130981032107194917497838173217380737132703287a19180213098103210917497838173217380737132703287a17031213098103210917497838173217380737132703287a1983021303210817321738073703287a18471213032108173217387a1213032108173217370313270
private theorem box27686_4_gram411_checked : box27686_4_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram410_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram411_run (by decide +kernel)

private def box27686_4_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram410_right.bind (run row27686Orientation.signs 5 0x80737032321081732173))).map Grid.toRows)
private def box27686_4_gram412_run0 : Option (Grid 12) := box27686_4_gram412_run0Rows.map Grid.ofRows
private theorem box27686_4_gram412_run0_eq : (box27686_4_gram410_right.bind (run row27686Orientation.signs 5 0x80737032321081732173)) = box27686_4_gram412_run0 := by decide +kernel

private theorem box27686_4_gram412_run : box27686_4_gram410_right.bind (run row27686Orientation.signs 5 0x80737032321081732173) = box27686_4_gram412_run0 :=
  box27686_4_gram412_run0_eq

private def box27686_4_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram412_run0 0 0 1 7 (-39373272796631) false).map Grid.toRows)
private def box27686_4_gram412_left : Option (Grid 12) := box27686_4_gram412_leftRows.map Grid.ofRows
private theorem box27686_4_gram412_left_eq : splitChild? row27686Orientation.signs box27686_4_gram412_run0 0 0 1 7 (-39373272796631) false = box27686_4_gram412_left := by decide +kernel

private def box27686_4_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram412_run0 0 0 1 7 (-39373272796631) true).map Grid.toRows)
private def box27686_4_gram412_right : Option (Grid 12) := box27686_4_gram412_rightRows.map Grid.ofRows
private theorem box27686_4_gram412_right_eq : splitChild? row27686Orientation.signs box27686_4_gram412_run0 0 0 1 7 (-39373272796631) true = box27686_4_gram412_right := by decide +kernel

private def box27686_4_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram412_left.bind (run row27686Orientation.signs 26 0xa871874184908190981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830))).map Grid.toRows)
private def box27686_4_gram413_run0 : Option (Grid 12) := box27686_4_gram413_run0Rows.map Grid.ofRows
private theorem box27686_4_gram413_run0_eq : (box27686_4_gram412_left.bind (run row27686Orientation.signs 26 0xa871874184908190981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830)) = box27686_4_gram413_run0 := by decide +kernel

private theorem box27686_4_gram413_run : box27686_4_gram412_left.bind (run row27686Orientation.signs 26 0xa871874184908190981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830) = box27686_4_gram413_run0 :=
  box27686_4_gram413_run0_eq

def box27686_4_gram413 : Tree 12 := .close 26 0xa871874184908190981080947184917481749783807387a1408184718490981084a7917497838173807387a1a471847170319830
private theorem box27686_4_gram413_checked : box27686_4_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram412_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram413_run (by decide +kernel)

private def box27686_4_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram412_right.bind (run row27686Orientation.signs 13 0x2130321021303210213032108173217363722130321021732130))).map Grid.toRows)
private def box27686_4_gram414_run0 : Option (Grid 12) := box27686_4_gram414_run0Rows.map Grid.ofRows
private theorem box27686_4_gram414_run0_eq : (box27686_4_gram412_right.bind (run row27686Orientation.signs 13 0x2130321021303210213032108173217363722130321021732130)) = box27686_4_gram414_run0 := by decide +kernel

private theorem box27686_4_gram414_run : box27686_4_gram412_right.bind (run row27686Orientation.signs 13 0x2130321021303210213032108173217363722130321021732130) = box27686_4_gram414_run0 :=
  box27686_4_gram414_run0_eq

private def box27686_4_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram414_run0 0 0 1 10 (39373272796630) false).map Grid.toRows)
private def box27686_4_gram414_left : Option (Grid 12) := box27686_4_gram414_leftRows.map Grid.ofRows
private theorem box27686_4_gram414_left_eq : splitChild? row27686Orientation.signs box27686_4_gram414_run0 0 0 1 10 (39373272796630) false = box27686_4_gram414_left := by decide +kernel

private def box27686_4_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram414_run0 0 0 1 10 (39373272796630) true).map Grid.toRows)
private def box27686_4_gram414_right : Option (Grid 12) := box27686_4_gram414_rightRows.map Grid.ofRows
private theorem box27686_4_gram414_right_eq : splitChild? row27686Orientation.signs box27686_4_gram414_run0 0 0 1 10 (39373272796630) true = box27686_4_gram414_right := by decide +kernel

private def box27686_4_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram414_left.bind (run row27686Orientation.signs 18 0x82b6b283b36263878672637276326371b283618286726372b3a88273765387a175a1a371))).map Grid.toRows)
private def box27686_4_gram415_run0 : Option (Grid 12) := box27686_4_gram415_run0Rows.map Grid.ofRows
private theorem box27686_4_gram415_run0_eq : (box27686_4_gram414_left.bind (run row27686Orientation.signs 18 0x82b6b283b36263878672637276326371b283618286726372b3a88273765387a175a1a371)) = box27686_4_gram415_run0 := by decide +kernel

private theorem box27686_4_gram415_run : box27686_4_gram414_left.bind (run row27686Orientation.signs 18 0x82b6b283b36263878672637276326371b283618286726372b3a88273765387a175a1a371) = box27686_4_gram415_run0 :=
  box27686_4_gram415_run0_eq

def box27686_4_gram415 : Tree 12 := .close 18 0x82b6b283b36263878672637276326371b283618286726372b3a88273765387a175a1a371
private theorem box27686_4_gram415_checked : box27686_4_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram415_run (by decide +kernel)

private def box27686_4_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram414_right.bind (run row27686Orientation.signs 11 0x765352738672637285a1857153718273765387a175a1))).map Grid.toRows)
private def box27686_4_gram416_run0 : Option (Grid 12) := box27686_4_gram416_run0Rows.map Grid.ofRows
private theorem box27686_4_gram416_run0_eq : (box27686_4_gram414_right.bind (run row27686Orientation.signs 11 0x765352738672637285a1857153718273765387a175a1)) = box27686_4_gram416_run0 := by decide +kernel

private theorem box27686_4_gram416_run : box27686_4_gram414_right.bind (run row27686Orientation.signs 11 0x765352738672637285a1857153718273765387a175a1) = box27686_4_gram416_run0 :=
  box27686_4_gram416_run0_eq

private def box27686_4_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram416_run0 0 0 3 7 (47365958713137) false).map Grid.toRows)
private def box27686_4_gram416_left : Option (Grid 12) := box27686_4_gram416_leftRows.map Grid.ofRows
private theorem box27686_4_gram416_left_eq : splitChild? row27686Orientation.signs box27686_4_gram416_run0 0 0 3 7 (47365958713137) false = box27686_4_gram416_left := by decide +kernel

private def box27686_4_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram416_run0 0 0 3 7 (47365958713137) true).map Grid.toRows)
private def box27686_4_gram416_right : Option (Grid 12) := box27686_4_gram416_rightRows.map Grid.ofRows
private theorem box27686_4_gram416_right_eq : splitChild? row27686Orientation.signs box27686_4_gram416_run0 0 0 3 7 (47365958713137) true = box27686_4_gram416_right := by decide +kernel

private def box27686_4_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram416_left.bind (run row27686Orientation.signs 19 0x8162615252a1a271213032105286216585738273618287a18621213032108273527381732173))).map Grid.toRows)
private def box27686_4_gram417_run0 : Option (Grid 12) := box27686_4_gram417_run0Rows.map Grid.ofRows
private theorem box27686_4_gram417_run0_eq : (box27686_4_gram416_left.bind (run row27686Orientation.signs 19 0x8162615252a1a271213032105286216585738273618287a18621213032108273527381732173)) = box27686_4_gram417_run0 := by decide +kernel

private theorem box27686_4_gram417_run : box27686_4_gram416_left.bind (run row27686Orientation.signs 19 0x8162615252a1a271213032105286216585738273618287a18621213032108273527381732173) = box27686_4_gram417_run0 :=
  box27686_4_gram417_run0_eq

def box27686_4_gram417 : Tree 12 := .close 19 0x8162615252a1a271213032105286216585738273618287a18621213032108273527381732173
private theorem box27686_4_gram417_checked : box27686_4_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram416_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram417_run (by decide +kernel)

private def box27686_4_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram416_right.bind (run row27686Orientation.signs 32 0x218661758265867352636182637276322130321063a8a68585738273a653635287a185a1862121306120321086a561a5a68585738273527381732173a65360726352a37153717031))).map Grid.toRows)
private def box27686_4_gram418_run0 : Option (Grid 12) := box27686_4_gram418_run0Rows.map Grid.ofRows
private theorem box27686_4_gram418_run0_eq : (box27686_4_gram416_right.bind (run row27686Orientation.signs 32 0x218661758265867352636182637276322130321063a8a68585738273a653635287a185a1862121306120321086a561a5a68585738273527381732173a65360726352a37153717031)) = box27686_4_gram418_run0 := by decide +kernel

private def box27686_4_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram418_run0.bind (run row27686Orientation.signs 4 0x2186617582658673))).map Grid.toRows)
private def box27686_4_gram418_run32 : Option (Grid 12) := box27686_4_gram418_run32Rows.map Grid.ofRows
private theorem box27686_4_gram418_run32_eq : (box27686_4_gram418_run0.bind (run row27686Orientation.signs 4 0x2186617582658673)) = box27686_4_gram418_run32 := by decide +kernel

private theorem box27686_4_gram418_run : box27686_4_gram416_right.bind (run row27686Orientation.signs 36 0x218661758265867352636182637276322130321063a8a68585738273a653635287a185a1862121306120321086a561a5a68585738273527381732173a65360726352a37153717031) = box27686_4_gram418_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x218661758265867352636182637276322130321063a8a68585738273a653635287a185a1862121306120321086a561a5a68585738273527381732173a65360726352a37153717031 box27686_4_gram418_run0_eq (box27686_4_gram418_run32_eq)

def box27686_4_gram418 : Tree 12 := .close 36 0x218661758265867352636182637276322130321063a8a68585738273a653635287a185a1862121306120321086a561a5a68585738273527381732173a65360726352a37153717031
private theorem box27686_4_gram418_checked : box27686_4_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram418_run (by decide +kernel)

def box27686_4_gram416 : Tree 12 := .split 11 0x765352738672637285a1857153718273765387a175a1 3 7 (47365958713137) box27686_4_gram417 box27686_4_gram418
private theorem box27686_4_gram416_checked : box27686_4_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram414_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram416_run box27686_4_gram416_left_eq box27686_4_gram416_right_eq box27686_4_gram417_checked box27686_4_gram418_checked

def box27686_4_gram414 : Tree 12 := .split 13 0x2130321021303210213032108173217363722130321021732130 1 10 (39373272796630) box27686_4_gram415 box27686_4_gram416
private theorem box27686_4_gram414_checked : box27686_4_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram412_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram414_run box27686_4_gram414_left_eq box27686_4_gram414_right_eq box27686_4_gram415_checked box27686_4_gram416_checked

def box27686_4_gram412 : Tree 12 := .split 5 0x80737032321081732173 1 7 (-39373272796631) box27686_4_gram413 box27686_4_gram414
private theorem box27686_4_gram412_checked : box27686_4_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram412_run box27686_4_gram412_left_eq box27686_4_gram412_right_eq box27686_4_gram413_checked box27686_4_gram414_checked

def box27686_4_gram410 : Tree 12 := .split 1 0x87a1 3 7 (35262457621391) box27686_4_gram411 box27686_4_gram412
theorem box27686_4_gram410_checked : box27686_4_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram409_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram410_run box27686_4_gram410_left_eq box27686_4_gram410_right_eq box27686_4_gram411_checked box27686_4_gram412_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
