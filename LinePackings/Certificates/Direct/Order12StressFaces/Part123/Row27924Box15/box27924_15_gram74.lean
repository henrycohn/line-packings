module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27924Box15.Bounds

/-! # Gram checks for row 27924 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27924_15_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram60_right.bind (run row27924Orientation.signs 15 0x42514350321076b9b3978273b75350212130321021303210b79397833271))).map Grid.toRows)
private def box27924_15_gram74_run0 : Option (Grid 12) := box27924_15_gram74_run0Rows.map Grid.ofRows
private theorem box27924_15_gram74_run0_eq : (box27924_15_gram60_right.bind (run row27924Orientation.signs 15 0x42514350321076b9b3978273b75350212130321021303210b79397833271)) = box27924_15_gram74_run0 := by decide +kernel

private theorem box27924_15_gram74_run : box27924_15_gram60_right.bind (run row27924Orientation.signs 15 0x42514350321076b9b3978273b75350212130321021303210b79397833271) = box27924_15_gram74_run0 :=
  box27924_15_gram74_run0_eq

private def box27924_15_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram74_run0 0 0 1 7 (-81569979923895) false).map Grid.toRows)
private def box27924_15_gram74_left : Option (Grid 12) := box27924_15_gram74_leftRows.map Grid.ofRows
private theorem box27924_15_gram74_left_eq : splitChild? row27924Orientation.signs box27924_15_gram74_run0 0 0 1 7 (-81569979923895) false = box27924_15_gram74_left := by decide +kernel

private def box27924_15_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram74_run0 0 0 1 7 (-81569979923895) true).map Grid.toRows)
private def box27924_15_gram74_right : Option (Grid 12) := box27924_15_gram74_rightRows.map Grid.ofRows
private theorem box27924_15_gram74_right_eq : splitChild? row27924Orientation.signs box27924_15_gram74_run0 0 0 1 7 (-81569979923895) true = box27924_15_gram74_right := by decide +kernel

private def box27924_15_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram74_left.bind (run row27924Orientation.signs 32 0x6173a06291527032a28184715271213063203210427121303210819392738273605221303210502121309175a784917350438672615254714371827152713271))).map Grid.toRows)
private def box27924_15_gram75_run0 : Option (Grid 12) := box27924_15_gram75_run0Rows.map Grid.ofRows
private theorem box27924_15_gram75_run0_eq : (box27924_15_gram74_left.bind (run row27924Orientation.signs 32 0x6173a06291527032a28184715271213063203210427121303210819392738273605221303210502121309175a784917350438672615254714371827152713271)) = box27924_15_gram75_run0 := by decide +kernel

private theorem box27924_15_gram75_run : box27924_15_gram74_left.bind (run row27924Orientation.signs 32 0x6173a06291527032a28184715271213063203210427121303210819392738273605221303210502121309175a784917350438672615254714371827152713271) = box27924_15_gram75_run0 :=
  box27924_15_gram75_run0_eq

private def box27924_15_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram75_run0 0 0 3 7 (93671602799263) false).map Grid.toRows)
private def box27924_15_gram75_left : Option (Grid 12) := box27924_15_gram75_leftRows.map Grid.ofRows
private theorem box27924_15_gram75_left_eq : splitChild? row27924Orientation.signs box27924_15_gram75_run0 0 0 3 7 (93671602799263) false = box27924_15_gram75_left := by decide +kernel

private def box27924_15_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram75_run0 0 0 3 7 (93671602799263) true).map Grid.toRows)
private def box27924_15_gram75_right : Option (Grid 12) := box27924_15_gram75_rightRows.map Grid.ofRows
private theorem box27924_15_gram75_right_eq : splitChild? row27924Orientation.signs box27924_15_gram75_run0 0 0 3 7 (93671602799263) true = box27924_15_gram75_right := by decide +kernel

private def box27924_15_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram75_left.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b75364a2a0626052a791a281847140318621ba9061a8b897b397b0975097b475a184a084b79397839573827391738173617390738073b753b2535371437170318621))).map Grid.toRows)
private def box27924_15_gram76_run0 : Option (Grid 12) := box27924_15_gram76_run0Rows.map Grid.ofRows
private theorem box27924_15_gram76_run0_eq : (box27924_15_gram75_left.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b75364a2a0626052a791a281847140318621ba9061a8b897b397b0975097b475a184a084b79397839573827391738173617390738073b753b2535371437170318621)) = box27924_15_gram76_run0 := by decide +kernel

private def box27924_15_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram76_run0.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b753))).map Grid.toRows)
private def box27924_15_gram76_run32 : Option (Grid 12) := box27924_15_gram76_run32Rows.map Grid.ofRows
private theorem box27924_15_gram76_run32_eq : (box27924_15_gram76_run0.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b753)) = box27924_15_gram76_run32 := by decide +kernel

private def box27924_15_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram76_run32.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4))).map Grid.toRows)
private def box27924_15_gram76_run64 : Option (Grid 12) := box27924_15_gram76_run64Rows.map Grid.ofRows
private theorem box27924_15_gram76_run64_eq : (box27924_15_gram76_run32.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4)) = box27924_15_gram76_run64 := by decide +kernel

private def box27924_15_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram76_run64.bind (run row27924Orientation.signs 13 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790))).map Grid.toRows)
private def box27924_15_gram76_run96 : Option (Grid 12) := box27924_15_gram76_run96Rows.map Grid.ofRows
private theorem box27924_15_gram76_run96_eq : (box27924_15_gram76_run64.bind (run row27924Orientation.signs 13 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790)) = box27924_15_gram76_run96 := by decide +kernel

private theorem box27924_15_gram76_run : box27924_15_gram75_left.bind (run row27924Orientation.signs 109 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b75364a2a0626052a791a281847140318621ba9061a8b897b397b0975097b475a184a084b79397839573827391738173617390738073b753b2535371437170318621) = box27924_15_gram76_run96 :=
  run_from_eq row27924Orientation.signs 32 77 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b75364a2a0626052a791a281847140318621ba9061a8b897b397b0975097b475a184a084b79397839573827391738173617390738073b753b2535371437170318621 box27924_15_gram76_run0_eq (run_from_eq row27924Orientation.signs 32 45 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b753 box27924_15_gram76_run32_eq (run_from_eq row27924Orientation.signs 32 13 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4 box27924_15_gram76_run64_eq (box27924_15_gram76_run96_eq)))

def box27924_15_gram76 : Tree 12 := .close 109 0x92b6b2a696a5a57465749673ba53a372ba627632a281a721a790a590a190a8b964a8b397b2a6a39563b4a574a17465b38673b753ba43ba62a062a3527632a281a081a721a790a590632064a8b397b2a6a395b47586b463b460b4a574a174b073b753ba43ba62a062a352a791a281a721862163216021a59064a861a8b397b2a6a395b475ba84a784a184a084a5748193b873957392739173b75364a2a0626052a791a281847140318621ba9061a8b897b397b0975097b475a184a084b79397839573827391738173617390738073b753b2535371437170318621
private theorem box27924_15_gram76_checked : box27924_15_gram76.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram75_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram76_run (by decide +kernel)

private def box27924_15_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram75_right.bind (run row27924Orientation.signs 26 0x42a8a2b6ba84b873b2738273b753a28184714271ba9021303210b397b475a084b79381939783827391732173b0738073b7533271))).map Grid.toRows)
private def box27924_15_gram77_run0 : Option (Grid 12) := box27924_15_gram77_run0Rows.map Grid.ofRows
private theorem box27924_15_gram77_run0_eq : (box27924_15_gram75_right.bind (run row27924Orientation.signs 26 0x42a8a2b6ba84b873b2738273b753a28184714271ba9021303210b397b475a084b79381939783827391732173b0738073b7533271)) = box27924_15_gram77_run0 := by decide +kernel

private theorem box27924_15_gram77_run : box27924_15_gram75_right.bind (run row27924Orientation.signs 26 0x42a8a2b6ba84b873b2738273b753a28184714271ba9021303210b397b475a084b79381939783827391732173b0738073b7533271) = box27924_15_gram77_run0 :=
  box27924_15_gram77_run0_eq

def box27924_15_gram77 : Tree 12 := .close 26 0x42a8a2b6ba84b873b2738273b753a28184714271ba9021303210b397b475a084b79381939783827391732173b0738073b7533271
private theorem box27924_15_gram77_checked : box27924_15_gram77.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram75_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram77_run (by decide +kernel)

def box27924_15_gram75 : Tree 12 := .split 32 0x6173a06291527032a28184715271213063203210427121303210819392738273605221303210502121309175a784917350438672615254714371827152713271 3 7 (93671602799263) box27924_15_gram76 box27924_15_gram77
private theorem box27924_15_gram75_checked : box27924_15_gram75.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram74_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram75_run box27924_15_gram75_left_eq box27924_15_gram75_right_eq box27924_15_gram76_checked box27924_15_gram77_checked

private def box27924_15_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram74_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471))).map Grid.toRows)
private def box27924_15_gram78_run0 : Option (Grid 12) := box27924_15_gram78_run0Rows.map Grid.ofRows
private theorem box27924_15_gram78_run0_eq : (box27924_15_gram74_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471)) = box27924_15_gram78_run0 := by decide +kernel

private theorem box27924_15_gram78_run : box27924_15_gram74_right.bind (run row27924Orientation.signs 8 0xa574a791a784a1848471917381735471) = box27924_15_gram78_run0 :=
  box27924_15_gram78_run0_eq

private def box27924_15_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram78_run0 0 0 3 7 (93671602799263) false).map Grid.toRows)
private def box27924_15_gram78_left : Option (Grid 12) := box27924_15_gram78_leftRows.map Grid.ofRows
private theorem box27924_15_gram78_left_eq : splitChild? row27924Orientation.signs box27924_15_gram78_run0 0 0 3 7 (93671602799263) false = box27924_15_gram78_left := by decide +kernel

private def box27924_15_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram78_run0 0 0 3 7 (93671602799263) true).map Grid.toRows)
private def box27924_15_gram78_right : Option (Grid 12) := box27924_15_gram78_rightRows.map Grid.ofRows
private theorem box27924_15_gram78_right_eq : splitChild? row27924Orientation.signs box27924_15_gram78_run0 0 0 3 7 (93671602799263) true = box27924_15_gram78_right := by decide +kernel

private def box27924_15_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram78_left.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174b753a791a781b397529792a5a295a574a174a7919475a784a184a1749573927391739073b753a791847192714031b397a184b793978391738173537143717031))).map Grid.toRows)
private def box27924_15_gram79_run0 : Option (Grid 12) := box27924_15_gram79_run0Rows.map Grid.ofRows
private theorem box27924_15_gram79_run0_eq : (box27924_15_gram78_left.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174b753a791a781b397529792a5a295a574a174a7919475a784a184a1749573927391739073b753a791847192714031b397a184b793978391738173537143717031)) = box27924_15_gram79_run0 := by decide +kernel

private def box27924_15_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram79_run0.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174))).map Grid.toRows)
private def box27924_15_gram79_run32 : Option (Grid 12) := box27924_15_gram79_run32Rows.map Grid.ofRows
private theorem box27924_15_gram79_run32_eq : (box27924_15_gram79_run0.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174)) = box27924_15_gram79_run32 := by decide +kernel

private def box27924_15_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram79_run32.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273))).map Grid.toRows)
private def box27924_15_gram79_run64 : Option (Grid 12) := box27924_15_gram79_run64Rows.map Grid.ofRows
private theorem box27924_15_gram79_run64_eq : (box27924_15_gram79_run32.bind (run row27924Orientation.signs 32 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273)) = box27924_15_gram79_run64 := by decide +kernel

private def box27924_15_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram79_run64.bind (run row27924Orientation.signs 1 0x60a9))).map Grid.toRows)
private def box27924_15_gram79_run96 : Option (Grid 12) := box27924_15_gram79_run96Rows.map Grid.ofRows
private theorem box27924_15_gram79_run96_eq : (box27924_15_gram79_run64.bind (run row27924Orientation.signs 1 0x60a9)) = box27924_15_gram79_run96 := by decide +kernel

private theorem box27924_15_gram79_run : box27924_15_gram78_left.bind (run row27924Orientation.signs 97 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174b753a791a781b397529792a5a295a574a174a7919475a784a184a1749573927391739073b753a791847192714031b397a184b793978391738173537143717031) = box27924_15_gram79_run96 :=
  run_from_eq row27924Orientation.signs 32 65 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174b753a791a781b397529792a5a295a574a174a7919475a784a184a1749573927391739073b753a791847192714031b397a184b793978391738173537143717031 box27924_15_gram79_run0_eq (run_from_eq row27924Orientation.signs 32 33 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174 box27924_15_gram79_run32_eq (run_from_eq row27924Orientation.signs 32 1 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273 box27924_15_gram79_run64_eq (box27924_15_gram79_run96_eq)))

private def box27924_15_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram79_run96 0 0 1 7 (-76400619126866) false).map Grid.toRows)
private def box27924_15_gram79_left : Option (Grid 12) := box27924_15_gram79_leftRows.map Grid.ofRows
private theorem box27924_15_gram79_left_eq : splitChild? row27924Orientation.signs box27924_15_gram79_run96 0 0 1 7 (-76400619126866) false = box27924_15_gram79_left := by decide +kernel

private def box27924_15_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27924Orientation.signs box27924_15_gram79_run96 0 0 1 7 (-76400619126866) true).map Grid.toRows)
private def box27924_15_gram79_right : Option (Grid 12) := box27924_15_gram79_rightRows.map Grid.ofRows
private theorem box27924_15_gram79_right_eq : splitChild? row27924Orientation.signs box27924_15_gram79_run96 0 0 1 7 (-76400619126866) true = box27924_15_gram79_right := by decide +kernel

private def box27924_15_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram79_left.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465b3ba62a2818271a721a890a790a190213096206320321060a9a2b6b2a6a094a17492739173817390738073b253ba43a062a3525471537143713271703194a021303210))).map Grid.toRows)
private def box27924_15_gram80_run0 : Option (Grid 12) := box27924_15_gram80_run0Rows.map Grid.ofRows
private theorem box27924_15_gram80_run0_eq : (box27924_15_gram79_left.bind (run row27924Orientation.signs 32 0x92b6b2a696a5a57465b3ba62a2818271a721a890a790a190213096206320321060a9a2b6b2a6a094a17492739173817390738073b253ba43a062a3525471537143713271703194a021303210)) = box27924_15_gram80_run0 := by decide +kernel

private def box27924_15_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram80_run0.bind (run row27924Orientation.signs 6 0x92b6b2a696a5a57465b3ba62))).map Grid.toRows)
private def box27924_15_gram80_run32 : Option (Grid 12) := box27924_15_gram80_run32Rows.map Grid.ofRows
private theorem box27924_15_gram80_run32_eq : (box27924_15_gram80_run0.bind (run row27924Orientation.signs 6 0x92b6b2a696a5a57465b3ba62)) = box27924_15_gram80_run32 := by decide +kernel

private theorem box27924_15_gram80_run : box27924_15_gram79_left.bind (run row27924Orientation.signs 38 0x92b6b2a696a5a57465b3ba62a2818271a721a890a790a190213096206320321060a9a2b6b2a6a094a17492739173817390738073b253ba43a062a3525471537143713271703194a021303210) = box27924_15_gram80_run32 :=
  run_from_eq row27924Orientation.signs 32 6 0x92b6b2a696a5a57465b3ba62a2818271a721a890a790a190213096206320321060a9a2b6b2a6a094a17492739173817390738073b253ba43a062a3525471537143713271703194a021303210 box27924_15_gram80_run0_eq (box27924_15_gram80_run32_eq)

def box27924_15_gram80 : Tree 12 := .close 38 0x92b6b2a696a5a57465b3ba62a2818271a721a890a790a190213096206320321060a9a2b6b2a6a094a17492739173817390738073b253ba43a062a3525471537143713271703194a021303210
private theorem box27924_15_gram80_checked : box27924_15_gram80.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram79_left = true :=
  Tree.checkToFrom_close_eq box27924_15_gram80_run (by decide +kernel)

private def box27924_15_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram79_right.bind (run row27924Orientation.signs 23 0x90a490737092a072a7914031a72121303297a2b692a5a2959475a574a1749173b253ba43a7915471537143717031))).map Grid.toRows)
private def box27924_15_gram81_run0 : Option (Grid 12) := box27924_15_gram81_run0Rows.map Grid.ofRows
private theorem box27924_15_gram81_run0_eq : (box27924_15_gram79_right.bind (run row27924Orientation.signs 23 0x90a490737092a072a7914031a72121303297a2b692a5a2959475a574a1749173b253ba43a7915471537143717031)) = box27924_15_gram81_run0 := by decide +kernel

private theorem box27924_15_gram81_run : box27924_15_gram79_right.bind (run row27924Orientation.signs 23 0x90a490737092a072a7914031a72121303297a2b692a5a2959475a574a1749173b253ba43a7915471537143717031) = box27924_15_gram81_run0 :=
  box27924_15_gram81_run0_eq

def box27924_15_gram81 : Tree 12 := .close 23 0x90a490737092a072a7914031a72121303297a2b692a5a2959475a574a1749173b253ba43a7915471537143717031
private theorem box27924_15_gram81_checked : box27924_15_gram81.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram79_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram81_run (by decide +kernel)

def box27924_15_gram79 : Tree 12 := .split 97 0x60a9a06260a9962060b296702130b39752973297b2a692a5a574ba5365b260b276a2a072ba62a352a791a091a78132105297b2a692a5a395a295b475a574a1749273b073ba53b753a072a352a79121303210b3975297329792a5a395a295a574a781213032105297329792a5a574a174b753a791a7812190b397529792a5a574a174b753a791a781b397529792a5a295a574a174a7919475a784a184a1749573927391739073b753a791847192714031b397a184b793978391738173537143717031 1 7 (-76400619126866) box27924_15_gram80 box27924_15_gram81
private theorem box27924_15_gram79_checked : box27924_15_gram79.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram78_left = true :=
  Tree.checkToFrom_split_eq box27924_15_gram79_run box27924_15_gram79_left_eq box27924_15_gram79_right_eq box27924_15_gram80_checked box27924_15_gram81_checked

private def box27924_15_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram78_right.bind (run row27924Orientation.signs 32 0xa2b6a295a574b2739273b753ba43a543a352a791a281527121303210b397a2b692a5a395a295b475a574a1749573b27392739173b753ba43a7912130b397a395b475a184b79397839573827391738173b753537143713271))).map Grid.toRows)
private def box27924_15_gram82_run0 : Option (Grid 12) := box27924_15_gram82_run0Rows.map Grid.ofRows
private theorem box27924_15_gram82_run0_eq : (box27924_15_gram78_right.bind (run row27924Orientation.signs 32 0xa2b6a295a574b2739273b753ba43a543a352a791a281527121303210b397a2b692a5a395a295b475a574a1749573b27392739173b753ba43a7912130b397a395b475a184b79397839573827391738173b753537143713271)) = box27924_15_gram82_run0 := by decide +kernel

private def box27924_15_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27924_15_gram82_run0.bind (run row27924Orientation.signs 12 0xa2b6a295a574b2739273b753ba43a543a352a791a2815271))).map Grid.toRows)
private def box27924_15_gram82_run32 : Option (Grid 12) := box27924_15_gram82_run32Rows.map Grid.ofRows
private theorem box27924_15_gram82_run32_eq : (box27924_15_gram82_run0.bind (run row27924Orientation.signs 12 0xa2b6a295a574b2739273b753ba43a543a352a791a2815271)) = box27924_15_gram82_run32 := by decide +kernel

private theorem box27924_15_gram82_run : box27924_15_gram78_right.bind (run row27924Orientation.signs 44 0xa2b6a295a574b2739273b753ba43a543a352a791a281527121303210b397a2b692a5a395a295b475a574a1749573b27392739173b753ba43a7912130b397a395b475a184b79397839573827391738173b753537143713271) = box27924_15_gram82_run32 :=
  run_from_eq row27924Orientation.signs 32 12 0xa2b6a295a574b2739273b753ba43a543a352a791a281527121303210b397a2b692a5a395a295b475a574a1749573b27392739173b753ba43a7912130b397a395b475a184b79397839573827391738173b753537143713271 box27924_15_gram82_run0_eq (box27924_15_gram82_run32_eq)

def box27924_15_gram82 : Tree 12 := .close 44 0xa2b6a295a574b2739273b753ba43a543a352a791a281527121303210b397a2b692a5a395a295b475a574a1749573b27392739173b753ba43a7912130b397a395b475a184b79397839573827391738173b753537143713271
private theorem box27924_15_gram82_checked : box27924_15_gram82.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram78_right = true :=
  Tree.checkToFrom_close_eq box27924_15_gram82_run (by decide +kernel)

def box27924_15_gram78 : Tree 12 := .split 8 0xa574a791a784a1848471917381735471 3 7 (93671602799263) box27924_15_gram79 box27924_15_gram82
private theorem box27924_15_gram78_checked : box27924_15_gram78.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram74_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram78_run box27924_15_gram78_left_eq box27924_15_gram78_right_eq box27924_15_gram79_checked box27924_15_gram82_checked

def box27924_15_gram74 : Tree 12 := .split 15 0x42514350321076b9b3978273b75350212130321021303210b79397833271 1 7 (-81569979923895) box27924_15_gram75 box27924_15_gram78
theorem box27924_15_gram74_checked : box27924_15_gram74.checkToFrom row27924Orientation.signs (fun _ => false) box27924_15_gram60_right = true :=
  Tree.checkToFrom_split_eq box27924_15_gram74_run box27924_15_gram74_left_eq box27924_15_gram74_right_eq box27924_15_gram75_checked box27924_15_gram78_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
