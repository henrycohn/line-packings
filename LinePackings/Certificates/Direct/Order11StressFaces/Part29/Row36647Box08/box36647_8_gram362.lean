module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box08.Bounds

/-! # Gram checks for row 36647 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_8_gram362_run : box36647_8_gram330_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram330_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram330_right

private def box36647_8_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram330_right 0 0 4 6 (-172840822932960) false).map Grid.toRows)
private def box36647_8_gram362_left : Option (Grid 11) := box36647_8_gram362_leftRows.map Grid.ofRows
private theorem box36647_8_gram362_left_eq : splitChild? row36647Orientation.signs box36647_8_gram330_right 0 0 4 6 (-172840822932960) false = box36647_8_gram362_left := by decide +kernel

private def box36647_8_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram330_right 0 0 4 6 (-172840822932960) true).map Grid.toRows)
private def box36647_8_gram362_right : Option (Grid 11) := box36647_8_gram362_rightRows.map Grid.ofRows
private theorem box36647_8_gram362_right_eq : splitChild? row36647Orientation.signs box36647_8_gram330_right 0 0 4 6 (-172840822932960) true = box36647_8_gram362_right := by decide +kernel

private def box36647_8_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram362_left.bind (run row36647Orientation.signs 2 0xa4968694))).map Grid.toRows)
private def box36647_8_gram363_run0 : Option (Grid 11) := box36647_8_gram363_run0Rows.map Grid.ofRows
private theorem box36647_8_gram363_run0_eq : (box36647_8_gram362_left.bind (run row36647Orientation.signs 2 0xa4968694)) = box36647_8_gram363_run0 := by decide +kernel

private theorem box36647_8_gram363_run : box36647_8_gram362_left.bind (run row36647Orientation.signs 2 0xa4968694) = box36647_8_gram363_run0 :=
  box36647_8_gram363_run0_eq

private def box36647_8_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram363_run0 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram363_left : Option (Grid 11) := box36647_8_gram363_leftRows.map Grid.ofRows
private theorem box36647_8_gram363_left_eq : splitChild? row36647Orientation.signs box36647_8_gram363_run0 0 0 5 6 (122349429750258) false = box36647_8_gram363_left := by decide +kernel

private def box36647_8_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram363_run0 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram363_right : Option (Grid 11) := box36647_8_gram363_rightRows.map Grid.ofRows
private theorem box36647_8_gram363_right_eq : splitChild? row36647Orientation.signs box36647_8_gram363_run0 0 0 5 6 (122349429750258) true = box36647_8_gram363_right := by decide +kernel

private def box36647_8_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram363_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_8_gram364_run0 : Option (Grid 11) := box36647_8_gram364_run0Rows.map Grid.ofRows
private theorem box36647_8_gram364_run0_eq : (box36647_8_gram363_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_8_gram364_run0 := by decide +kernel

private theorem box36647_8_gram364_run : box36647_8_gram363_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_8_gram364_run0 :=
  box36647_8_gram364_run0_eq

private def box36647_8_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram364_run0 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram364_left : Option (Grid 11) := box36647_8_gram364_leftRows.map Grid.ofRows
private theorem box36647_8_gram364_left_eq : splitChild? row36647Orientation.signs box36647_8_gram364_run0 0 0 4 5 (84480884863232) false = box36647_8_gram364_left := by decide +kernel

private def box36647_8_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram364_run0 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram364_right : Option (Grid 11) := box36647_8_gram364_rightRows.map Grid.ofRows
private theorem box36647_8_gram364_right_eq : splitChild? row36647Orientation.signs box36647_8_gram364_run0 0 0 4 5 (84480884863232) true = box36647_8_gram364_right := by decide +kernel

private def box36647_8_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram364_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_8_gram365_run0 : Option (Grid 11) := box36647_8_gram365_run0Rows.map Grid.ofRows
private theorem box36647_8_gram365_run0_eq : (box36647_8_gram364_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_8_gram365_run0 := by decide +kernel

private theorem box36647_8_gram365_run : box36647_8_gram364_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_8_gram365_run0 :=
  box36647_8_gram365_run0_eq

private def box36647_8_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram365_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram365_left : Option (Grid 11) := box36647_8_gram365_leftRows.map Grid.ofRows
private theorem box36647_8_gram365_left_eq : splitChild? row36647Orientation.signs box36647_8_gram365_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram365_left := by decide +kernel

private def box36647_8_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram365_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram365_right : Option (Grid 11) := box36647_8_gram365_rightRows.map Grid.ofRows
private theorem box36647_8_gram365_right_eq : splitChild? row36647Orientation.signs box36647_8_gram365_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram365_right := by decide +kernel

private def box36647_8_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram365_left.bind (run row36647Orientation.signs 8 0x312032103120321082542154a0524251502131202154425142a621a6a465619498649154a4969564))).map Grid.toRows)
private def box36647_8_gram366_run0 : Option (Grid 11) := box36647_8_gram366_run0Rows.map Grid.ofRows
private theorem box36647_8_gram366_run0_eq : (box36647_8_gram365_left.bind (run row36647Orientation.signs 8 0x312032103120321082542154a0524251502131202154425142a621a6a465619498649154a4969564)) = box36647_8_gram366_run0 := by decide +kernel

private def box36647_8_gram366_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram366_run0.bind (run row36647Orientation.signs 8 0x312032103120321082542154a05242515021312021544251))).map Grid.toRows)
private def box36647_8_gram366_run8 : Option (Grid 11) := box36647_8_gram366_run8Rows.map Grid.ofRows
private theorem box36647_8_gram366_run8_eq : (box36647_8_gram366_run0.bind (run row36647Orientation.signs 8 0x312032103120321082542154a05242515021312021544251)) = box36647_8_gram366_run8 := by decide +kernel

private def box36647_8_gram366_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram366_run8.bind (run row36647Orientation.signs 4 0x3120321031203210))).map Grid.toRows)
private def box36647_8_gram366_run16 : Option (Grid 11) := box36647_8_gram366_run16Rows.map Grid.ofRows
private theorem box36647_8_gram366_run16_eq : (box36647_8_gram366_run8.bind (run row36647Orientation.signs 4 0x3120321031203210)) = box36647_8_gram366_run16 := by decide +kernel

private theorem box36647_8_gram366_run : box36647_8_gram365_left.bind (run row36647Orientation.signs 20 0x312032103120321082542154a0524251502131202154425142a621a6a465619498649154a4969564) = box36647_8_gram366_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x312032103120321082542154a0524251502131202154425142a621a6a465619498649154a4969564 box36647_8_gram366_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x312032103120321082542154a05242515021312021544251 box36647_8_gram366_run8_eq (box36647_8_gram366_run16_eq))

private def box36647_8_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram366_run16 0 0 5 6 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram366_left : Option (Grid 11) := box36647_8_gram366_leftRows.map Grid.ofRows
private theorem box36647_8_gram366_left_eq : splitChild? row36647Orientation.signs box36647_8_gram366_run16 0 0 5 6 (109726581454583) false = box36647_8_gram366_left := by decide +kernel

private def box36647_8_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram366_run16 0 0 5 6 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram366_right : Option (Grid 11) := box36647_8_gram366_rightRows.map Grid.ofRows
private theorem box36647_8_gram366_right_eq : splitChild? row36647Orientation.signs box36647_8_gram366_run16 0 0 5 6 (109726581454583) true = box36647_8_gram366_right := by decide +kernel

private def box36647_8_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram366_left.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195a465a265a16571659564615476526152))).map Grid.toRows)
private def box36647_8_gram367_run0 : Option (Grid 11) := box36647_8_gram367_run0Rows.map Grid.ofRows
private theorem box36647_8_gram367_run0_eq : (box36647_8_gram366_left.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195a465a265a16571659564615476526152)) = box36647_8_gram367_run0 := by decide +kernel

private def box36647_8_gram367_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run0.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195))).map Grid.toRows)
private def box36647_8_gram367_run8 : Option (Grid 11) := box36647_8_gram367_run8Rows.map Grid.ofRows
private theorem box36647_8_gram367_run8_eq : (box36647_8_gram367_run0.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195)) = box36647_8_gram367_run8 := by decide +kernel

private def box36647_8_gram367_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run8.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a452))).map Grid.toRows)
private def box36647_8_gram367_run16 : Option (Grid 11) := box36647_8_gram367_run16Rows.map Grid.ofRows
private theorem box36647_8_gram367_run16_eq : (box36647_8_gram367_run8.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a452)) = box36647_8_gram367_run16 := by decide +kernel

private def box36647_8_gram367_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run16.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a9))).map Grid.toRows)
private def box36647_8_gram367_run24 : Option (Grid 11) := box36647_8_gram367_run24Rows.map Grid.ofRows
private theorem box36647_8_gram367_run24_eq : (box36647_8_gram367_run16.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a9)) = box36647_8_gram367_run24 := by decide +kernel

private def box36647_8_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run24.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a76598547154))).map Grid.toRows)
private def box36647_8_gram367_run32 : Option (Grid 11) := box36647_8_gram367_run32Rows.map Grid.ofRows
private theorem box36647_8_gram367_run32_eq : (box36647_8_gram367_run24.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a76598547154)) = box36647_8_gram367_run32 := by decide +kernel

private def box36647_8_gram367_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run32.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061))).map Grid.toRows)
private def box36647_8_gram367_run40 : Option (Grid 11) := box36647_8_gram367_run40Rows.map Grid.ofRows
private theorem box36647_8_gram367_run40_eq : (box36647_8_gram367_run32.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061)) = box36647_8_gram367_run40 := by decide +kernel

private def box36647_8_gram367_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run40.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765))).map Grid.toRows)
private def box36647_8_gram367_run48 : Option (Grid 11) := box36647_8_gram367_run48Rows.map Grid.ofRows
private theorem box36647_8_gram367_run48_eq : (box36647_8_gram367_run40.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765)) = box36647_8_gram367_run48 := by decide +kernel

private def box36647_8_gram367_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run48.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691))).map Grid.toRows)
private def box36647_8_gram367_run56 : Option (Grid 11) := box36647_8_gram367_run56Rows.map Grid.ofRows
private theorem box36647_8_gram367_run56_eq : (box36647_8_gram367_run48.bind (run row36647Orientation.signs 8 0x20a660a560755084a083708380738742a3427691)) = box36647_8_gram367_run56 := by decide +kernel

private def box36647_8_gram367_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram367_run56.bind (run row36647Orientation.signs 2 0x20a660a5))).map Grid.toRows)
private def box36647_8_gram367_run64 : Option (Grid 11) := box36647_8_gram367_run64Rows.map Grid.ofRows
private theorem box36647_8_gram367_run64_eq : (box36647_8_gram367_run56.bind (run row36647Orientation.signs 2 0x20a660a5)) = box36647_8_gram367_run64 := by decide +kernel

private theorem box36647_8_gram367_run : box36647_8_gram366_left.bind (run row36647Orientation.signs 66 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195a465a265a16571659564615476526152) = box36647_8_gram367_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195a465a265a16571659564615476526152 box36647_8_gram367_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195 box36647_8_gram367_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a452 box36647_8_gram367_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a9 box36647_8_gram367_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a76598547154 box36647_8_gram367_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061 box36647_8_gram367_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765 box36647_8_gram367_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x20a660a560755084a083708380738742a3427691 box36647_8_gram367_run56_eq (box36647_8_gram367_run64_eq))))))))

def box36647_8_gram367 : Tree 11 := .close 66 0x20a660a560755084a083708380738742a3427691706140518041821081a943a872a5a765985471547492a3929372605276915061804185a981a9927672a5a7659854715474926052a79176914051a021502185a985a692a692769154715421547492a45293a1a9617651745142a6927674957195a465a265a16571659564615476526152
private theorem box36647_8_gram367_checked : box36647_8_gram367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram366_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram367_run (by decide +kernel)

private def box36647_8_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram366_right.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a69276a465a26595647652615231203210))).map Grid.toRows)
private def box36647_8_gram368_run0 : Option (Grid 11) := box36647_8_gram368_run0Rows.map Grid.ofRows
private theorem box36647_8_gram368_run0_eq : (box36647_8_gram366_right.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a69276a465a26595647652615231203210)) = box36647_8_gram368_run0 := by decide +kernel

private def box36647_8_gram368_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run0.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a6))).map Grid.toRows)
private def box36647_8_gram368_run8 : Option (Grid 11) := box36647_8_gram368_run8Rows.map Grid.ofRows
private theorem box36647_8_gram368_run8_eq : (box36647_8_gram368_run0.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a6)) = box36647_8_gram368_run8 := by decide +kernel

private def box36647_8_gram368_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run8.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a1659562))).map Grid.toRows)
private def box36647_8_gram368_run16 : Option (Grid 11) := box36647_8_gram368_run16Rows.map Grid.ofRows
private theorem box36647_8_gram368_run16_eq : (box36647_8_gram368_run8.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a1659562)) = box36647_8_gram368_run16 := by decide +kernel

private def box36647_8_gram368_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run16.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a1659854615461525021))).map Grid.toRows)
private def box36647_8_gram368_run24 : Option (Grid 11) := box36647_8_gram368_run24Rows.map Grid.ofRows
private theorem box36647_8_gram368_run24_eq : (box36647_8_gram368_run16.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a1659854615461525021)) = box36647_8_gram368_run24 := by decide +kernel

private def box36647_8_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run24.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961))).map Grid.toRows)
private def box36647_8_gram368_run32 : Option (Grid 11) := box36647_8_gram368_run32Rows.map Grid.ofRows
private theorem box36647_8_gram368_run32_eq : (box36647_8_gram368_run24.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961)) = box36647_8_gram368_run32 := by decide +kernel

private def box36647_8_gram368_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run32.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a8429692769854))).map Grid.toRows)
private def box36647_8_gram368_run40 : Option (Grid 11) := box36647_8_gram368_run40Rows.map Grid.ofRows
private theorem box36647_8_gram368_run40_eq : (box36647_8_gram368_run32.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a8429692769854)) = box36647_8_gram368_run40 := by decide +kernel

private def box36647_8_gram368_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run40.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1))).map Grid.toRows)
private def box36647_8_gram368_run48 : Option (Grid 11) := box36647_8_gram368_run48Rows.map Grid.ofRows
private theorem box36647_8_gram368_run48_eq : (box36647_8_gram368_run40.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1)) = box36647_8_gram368_run48 := by decide +kernel

private def box36647_8_gram368_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run48.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a84296))).map Grid.toRows)
private def box36647_8_gram368_run56 : Option (Grid 11) := box36647_8_gram368_run56Rows.map Grid.ofRows
private theorem box36647_8_gram368_run56_eq : (box36647_8_gram368_run48.bind (run row36647Orientation.signs 8 0xa051502121a0a120a2102154a083a3428041a021321081a943a84296)) = box36647_8_gram368_run56 := by decide +kernel

private def box36647_8_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram368_run56.bind (run row36647Orientation.signs 6 0xa051502121a0a120a2102154))).map Grid.toRows)
private def box36647_8_gram368_run64 : Option (Grid 11) := box36647_8_gram368_run64Rows.map Grid.ofRows
private theorem box36647_8_gram368_run64_eq : (box36647_8_gram368_run56.bind (run row36647Orientation.signs 6 0xa051502121a0a120a2102154)) = box36647_8_gram368_run64 := by decide +kernel

private theorem box36647_8_gram368_run : box36647_8_gram366_right.bind (run row36647Orientation.signs 70 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a69276a465a26595647652615231203210) = box36647_8_gram368_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a69276a465a26595647652615231203210 box36647_8_gram368_run0_eq (run_from_eq row36647Orientation.signs 8 54 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a6 box36647_8_gram368_run8_eq (run_from_eq row36647Orientation.signs 8 46 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a1659562 box36647_8_gram368_run16_eq (run_from_eq row36647Orientation.signs 8 38 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a1659854615461525021 box36647_8_gram368_run24_eq (run_from_eq row36647Orientation.signs 8 30 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961 box36647_8_gram368_run32_eq (run_from_eq row36647Orientation.signs 8 22 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a8429692769854 box36647_8_gram368_run40_eq (run_from_eq row36647Orientation.signs 8 14 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1 box36647_8_gram368_run48_eq (run_from_eq row36647Orientation.signs 8 6 0xa051502121a0a120a2102154a083a3428041a021321081a943a84296 box36647_8_gram368_run56_eq (box36647_8_gram368_run64_eq))))))))

def box36647_8_gram368 : Tree 11 := .close 70 0xa051502121a0a120a2102154a083a3428041a021321081a943a8429631849854215443829562a452a34292a1405185a982a981a943a842969276985491547692a3929562a45293a192a1a961956185a99276a165985461546152502185a92154769292a1a9614296a16595626152854292a1a9619154215482a642a69276a465a26595647652615231203210
private theorem box36647_8_gram368_checked : box36647_8_gram368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram366_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram368_run (by decide +kernel)

def box36647_8_gram366 : Tree 11 := .split 20 0x312032103120321082542154a0524251502131202154425142a621a6a465619498649154a4969564 5 6 (109726581454583) box36647_8_gram367 box36647_8_gram368
private theorem box36647_8_gram366_checked : box36647_8_gram366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram365_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram366_run box36647_8_gram366_left_eq box36647_8_gram366_right_eq box36647_8_gram367_checked box36647_8_gram368_checked

private def box36647_8_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram365_right.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a661949154a452425142a621a6a46561949564))).map Grid.toRows)
private def box36647_8_gram369_run0 : Option (Grid 11) := box36647_8_gram369_run0Rows.map Grid.ofRows
private theorem box36647_8_gram369_run0_eq : (box36647_8_gram365_right.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a661949154a452425142a621a6a46561949564)) = box36647_8_gram369_run0 := by decide +kernel

private def box36647_8_gram369_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram369_run0.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a66194))).map Grid.toRows)
private def box36647_8_gram369_run8 : Option (Grid 11) := box36647_8_gram369_run8Rows.map Grid.ofRows
private theorem box36647_8_gram369_run8_eq : (box36647_8_gram369_run0.bind (run row36647Orientation.signs 8 0x51646154645261526542425142a621a66194)) = box36647_8_gram369_run8 := by decide +kernel

private def box36647_8_gram369_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram369_run8.bind (run row36647Orientation.signs 1 0x5164))).map Grid.toRows)
private def box36647_8_gram369_run16 : Option (Grid 11) := box36647_8_gram369_run16Rows.map Grid.ofRows
private theorem box36647_8_gram369_run16_eq : (box36647_8_gram369_run8.bind (run row36647Orientation.signs 1 0x5164)) = box36647_8_gram369_run16 := by decide +kernel

private theorem box36647_8_gram369_run : box36647_8_gram365_right.bind (run row36647Orientation.signs 17 0x51646154645261526542425142a621a661949154a452425142a621a6a46561949564) = box36647_8_gram369_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x51646154645261526542425142a621a661949154a452425142a621a6a46561949564 box36647_8_gram369_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x51646154645261526542425142a621a66194 box36647_8_gram369_run8_eq (box36647_8_gram369_run16_eq))

def box36647_8_gram369 : Tree 11 := .close 17 0x51646154645261526542425142a621a661949154a452425142a621a6a46561949564
private theorem box36647_8_gram369_checked : box36647_8_gram369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram365_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram369_run (by decide +kernel)

def box36647_8_gram365 : Tree 11 := .split 2 0x91549564 4 6 (-185463671228635) box36647_8_gram366 box36647_8_gram369
private theorem box36647_8_gram365_checked : box36647_8_gram365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram364_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram365_run box36647_8_gram365_left_eq box36647_8_gram365_right_eq box36647_8_gram366_checked box36647_8_gram369_checked

private def box36647_8_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram364_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_8_gram370_run0 : Option (Grid 11) := box36647_8_gram370_run0Rows.map Grid.ofRows
private theorem box36647_8_gram370_run0_eq : (box36647_8_gram364_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_8_gram370_run0 := by decide +kernel

private theorem box36647_8_gram370_run : box36647_8_gram364_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_8_gram370_run0 :=
  box36647_8_gram370_run0_eq

private def box36647_8_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram370_run0 0 0 4 6 (-185463671228635) false).map Grid.toRows)
private def box36647_8_gram370_left : Option (Grid 11) := box36647_8_gram370_leftRows.map Grid.ofRows
private theorem box36647_8_gram370_left_eq : splitChild? row36647Orientation.signs box36647_8_gram370_run0 0 0 4 6 (-185463671228635) false = box36647_8_gram370_left := by decide +kernel

private def box36647_8_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram370_run0 0 0 4 6 (-185463671228635) true).map Grid.toRows)
private def box36647_8_gram370_right : Option (Grid 11) := box36647_8_gram370_rightRows.map Grid.ofRows
private theorem box36647_8_gram370_right_eq : splitChild? row36647Orientation.signs box36647_8_gram370_run0 0 0 4 6 (-185463671228635) true = box36647_8_gram370_right := by decide +kernel

private def box36647_8_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram370_left.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a942a6a4969276a9649864956486547654))).map Grid.toRows)
private def box36647_8_gram371_run0 : Option (Grid 11) := box36647_8_gram371_run0Rows.map Grid.ofRows
private theorem box36647_8_gram371_run0_eq : (box36647_8_gram370_left.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a942a6a4969276a9649864956486547654)) = box36647_8_gram371_run0 := by decide +kernel

private def box36647_8_gram371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_run0.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a9))).map Grid.toRows)
private def box36647_8_gram371_run8 : Option (Grid 11) := box36647_8_gram371_run8Rows.map Grid.ofRows
private theorem box36647_8_gram371_run8_eq : (box36647_8_gram371_run0.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a9)) = box36647_8_gram371_run8 := by decide +kernel

private def box36647_8_gram371_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_run8.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a9))).map Grid.toRows)
private def box36647_8_gram371_run16 : Option (Grid 11) := box36647_8_gram371_run16Rows.map Grid.ofRows
private theorem box36647_8_gram371_run16_eq : (box36647_8_gram371_run8.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a9)) = box36647_8_gram371_run16 := by decide +kernel

private def box36647_8_gram371_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_run16.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a961312042966184))).map Grid.toRows)
private def box36647_8_gram371_run24 : Option (Grid 11) := box36647_8_gram371_run24Rows.map Grid.ofRows
private theorem box36647_8_gram371_run24_eq : (box36647_8_gram371_run16.bind (run row36647Orientation.signs 8 0x86a9618498643120321086a92154a961312042966184)) = box36647_8_gram371_run24 := by decide +kernel

private def box36647_8_gram371_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_run24.bind (run row36647Orientation.signs 3 0x86a961849864))).map Grid.toRows)
private def box36647_8_gram371_run32 : Option (Grid 11) := box36647_8_gram371_run32Rows.map Grid.ofRows
private theorem box36647_8_gram371_run32_eq : (box36647_8_gram371_run24.bind (run row36647Orientation.signs 3 0x86a961849864)) = box36647_8_gram371_run32 := by decide +kernel

private theorem box36647_8_gram371_run : box36647_8_gram370_left.bind (run row36647Orientation.signs 35 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a942a6a4969276a9649864956486547654) = box36647_8_gram371_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a942a6a4969276a9649864956486547654 box36647_8_gram371_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a9 box36647_8_gram371_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a9 box36647_8_gram371_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x86a9618498643120321086a92154a961312042966184 box36647_8_gram371_run24_eq (box36647_8_gram371_run32_eq))))

private def box36647_8_gram371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram371_run32 0 0 5 6 (109726581454583) false).map Grid.toRows)
private def box36647_8_gram371_left : Option (Grid 11) := box36647_8_gram371_leftRows.map Grid.ofRows
private theorem box36647_8_gram371_left_eq : splitChild? row36647Orientation.signs box36647_8_gram371_run32 0 0 5 6 (109726581454583) false = box36647_8_gram371_left := by decide +kernel

private def box36647_8_gram371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram371_run32 0 0 5 6 (109726581454583) true).map Grid.toRows)
private def box36647_8_gram371_right : Option (Grid 11) := box36647_8_gram371_rightRows.map Grid.ofRows
private theorem box36647_8_gram371_right_eq : splitChild? row36647Orientation.signs box36647_8_gram371_run32 0 0 5 6 (109726581454583) true = box36647_8_gram371_right := by decide +kernel

private def box36647_8_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465a2654265a16571652165956461546152))).map Grid.toRows)
private def box36647_8_gram372_run0 : Option (Grid 11) := box36647_8_gram372_run0Rows.map Grid.ofRows
private theorem box36647_8_gram372_run0_eq : (box36647_8_gram371_left.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465a2654265a16571652165956461546152)) = box36647_8_gram372_run0 := by decide +kernel

private def box36647_8_gram372_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465))).map Grid.toRows)
private def box36647_8_gram372_run8 : Option (Grid 11) := box36647_8_gram372_run8Rows.map Grid.ofRows
private theorem box36647_8_gram372_run8_eq : (box36647_8_gram372_run0.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465)) = box36647_8_gram372_run8 := by decide +kernel

private def box36647_8_gram372_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a9927698649154))).map Grid.toRows)
private def box36647_8_gram372_run16 : Option (Grid 11) := box36647_8_gram372_run16Rows.map Grid.ofRows
private theorem box36647_8_gram372_run16_eq : (box36647_8_gram372_run8.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a9927698649154)) = box36647_8_gram372_run16 := by decide +kernel

private def box36647_8_gram372_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1))).map Grid.toRows)
private def box36647_8_gram372_run24 : Option (Grid 11) := box36647_8_gram372_run24Rows.map Grid.ofRows
private theorem box36647_8_gram372_run24_eq : (box36647_8_gram372_run16.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1)) = box36647_8_gram372_run24 := by decide +kernel

private def box36647_8_gram372_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496))).map Grid.toRows)
private def box36647_8_gram372_run32 : Option (Grid 11) := box36647_8_gram372_run32Rows.map Grid.ofRows
private theorem box36647_8_gram372_run32_eq : (box36647_8_gram372_run24.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496)) = box36647_8_gram372_run32 := by decide +kernel

private def box36647_8_gram372_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392))).map Grid.toRows)
private def box36647_8_gram372_run40 : Option (Grid 11) := box36647_8_gram372_run40Rows.map Grid.ofRows
private theorem box36647_8_gram372_run40_eq : (box36647_8_gram372_run32.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392)) = box36647_8_gram372_run40 := by decide +kernel

private def box36647_8_gram372_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a9))).map Grid.toRows)
private def box36647_8_gram372_run48 : Option (Grid 11) := box36647_8_gram372_run48Rows.map Grid.ofRows
private theorem box36647_8_gram372_run48_eq : (box36647_8_gram372_run40.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a9)) = box36647_8_gram372_run48 := by decide +kernel

private def box36647_8_gram372_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a874969276))).map Grid.toRows)
private def box36647_8_gram372_run56 : Option (Grid 11) := box36647_8_gram372_run56Rows.map Grid.ofRows
private theorem box36647_8_gram372_run56_eq : (box36647_8_gram372_run48.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154749293727432321093a843a874969276)) = box36647_8_gram372_run56 := by decide +kernel

private def box36647_8_gram372_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram372_run56.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154))).map Grid.toRows)
private def box36647_8_gram372_run64 : Option (Grid 11) := box36647_8_gram372_run64Rows.map Grid.ofRows
private theorem box36647_8_gram372_run64_eq : (box36647_8_gram372_run56.bind (run row36647Orientation.signs 8 0x321032973197927672a5a76576947154)) = box36647_8_gram372_run64 := by decide +kernel

private theorem box36647_8_gram372_run : box36647_8_gram371_left.bind (run row36647Orientation.signs 72 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465a2654265a16571652165956461546152) = box36647_8_gram372_run64 :=
  run_from_eq row36647Orientation.signs 8 64 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465a2654265a16571652165956461546152 box36647_8_gram372_run0_eq (run_from_eq row36647Orientation.signs 8 56 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465 box36647_8_gram372_run8_eq (run_from_eq row36647Orientation.signs 8 48 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a9927698649154 box36647_8_gram372_run16_eq (run_from_eq row36647Orientation.signs 8 40 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1 box36647_8_gram372_run24_eq (run_from_eq row36647Orientation.signs 8 32 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496 box36647_8_gram372_run32_eq (run_from_eq row36647Orientation.signs 8 24 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392 box36647_8_gram372_run40_eq (run_from_eq row36647Orientation.signs 8 16 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a9 box36647_8_gram372_run48_eq (run_from_eq row36647Orientation.signs 8 8 0x321032973197927672a5a76576947154749293727432321093a843a874969276 box36647_8_gram372_run56_eq (box36647_8_gram372_run64_eq))))))))

def box36647_8_gram372 : Tree 11 := .close 72 0x321032973197927672a5a76576947154749293727432321093a843a87496927672a53184a792a34292a17691a96181a943a8927672a591547154a7927692a392956293a192a1a9619561312032107496927672a5318498649154a792769292a1a791a961956186a981a992769864915471547692437292a1a96195617451a465a2654265a16571652165956461546152
private theorem box36647_8_gram372_checked : box36647_8_gram372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram371_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram372_run (by decide +kernel)

private def box36647_8_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram371_right.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a16571656184986495648654765491546152954292a1a961956131203210))).map Grid.toRows)
private def box36647_8_gram373_run0 : Option (Grid 11) := box36647_8_gram373_run0Rows.map Grid.ofRows
private theorem box36647_8_gram373_run0_eq : (box36647_8_gram371_right.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a16571656184986495648654765491546152954292a1a961956131203210)) = box36647_8_gram373_run0 := by decide +kernel

private def box36647_8_gram373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run0.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a165716561849864956486547654))).map Grid.toRows)
private def box36647_8_gram373_run8 : Option (Grid 11) := box36647_8_gram373_run8Rows.map Grid.ofRows
private theorem box36647_8_gram373_run8_eq : (box36647_8_gram373_run0.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a165716561849864956486547654)) = box36647_8_gram373_run8 := by decide +kernel

private def box36647_8_gram373_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run8.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276))).map Grid.toRows)
private def box36647_8_gram373_run16 : Option (Grid 11) := box36647_8_gram373_run16Rows.map Grid.ofRows
private theorem box36647_8_gram373_run16_eq : (box36647_8_gram373_run8.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276)) = box36647_8_gram373_run16 := by decide +kernel

private def box36647_8_gram373_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run16.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1))).map Grid.toRows)
private def box36647_8_gram373_run24 : Option (Grid 11) := box36647_8_gram373_run24Rows.map Grid.ofRows
private theorem box36647_8_gram373_run24_eq : (box36647_8_gram373_run16.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1)) = box36647_8_gram373_run24 := by decide +kernel

private def box36647_8_gram373_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run24.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165))).map Grid.toRows)
private def box36647_8_gram373_run32 : Option (Grid 11) := box36647_8_gram373_run32Rows.map Grid.ofRows
private theorem box36647_8_gram373_run32_eq : (box36647_8_gram373_run24.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165)) = box36647_8_gram373_run32 := by decide +kernel

private def box36647_8_gram373_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run32.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561))).map Grid.toRows)
private def box36647_8_gram373_run40 : Option (Grid 11) := box36647_8_gram373_run40Rows.map Grid.ofRows
private theorem box36647_8_gram373_run40_eq : (box36647_8_gram373_run32.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561)) = box36647_8_gram373_run40 := by decide +kernel

private def box36647_8_gram373_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run40.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a16561849854))).map Grid.toRows)
private def box36647_8_gram373_run48 : Option (Grid 11) := box36647_8_gram373_run48Rows.map Grid.ofRows
private theorem box36647_8_gram373_run48_eq : (box36647_8_gram373_run40.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a16561849854)) = box36647_8_gram373_run48 := by decide +kernel

private def box36647_8_gram373_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run48.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a9))).map Grid.toRows)
private def box36647_8_gram373_run56 : Option (Grid 11) := box36647_8_gram373_run56Rows.map Grid.ofRows
private theorem box36647_8_gram373_run56_eq : (box36647_8_gram373_run48.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a9)) = box36647_8_gram373_run56 := by decide +kernel

private def box36647_8_gram373_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run56.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a49154715421547492))).map Grid.toRows)
private def box36647_8_gram373_run64 : Option (Grid 11) := box36647_8_gram373_run64Rows.map Grid.ofRows
private theorem box36647_8_gram373_run64_eq : (box36647_8_gram373_run56.bind (run row36647Orientation.signs 8 0x54313120321043a85397319732a49154715421547492)) = box36647_8_gram373_run64 := by decide +kernel

private def box36647_8_gram373_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram373_run64.bind (run row36647Orientation.signs 3 0x543131203210))).map Grid.toRows)
private def box36647_8_gram373_run72 : Option (Grid 11) := box36647_8_gram373_run72Rows.map Grid.ofRows
private theorem box36647_8_gram373_run72_eq : (box36647_8_gram373_run64.bind (run row36647Orientation.signs 3 0x543131203210)) = box36647_8_gram373_run72 := by decide +kernel

private theorem box36647_8_gram373_run : box36647_8_gram371_right.bind (run row36647Orientation.signs 75 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a16571656184986495648654765491546152954292a1a961956131203210) = box36647_8_gram373_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a16571656184986495648654765491546152954292a1a961956131203210 box36647_8_gram373_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a165716561849864956486547654 box36647_8_gram373_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276 box36647_8_gram373_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1 box36647_8_gram373_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165 box36647_8_gram373_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561 box36647_8_gram373_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a16561849854 box36647_8_gram373_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a9 box36647_8_gram373_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x54313120321043a85397319732a49154715421547492 box36647_8_gram373_run64_eq (box36647_8_gram373_run72_eq)))))))))

def box36647_8_gram373 : Tree 11 := .close 75 0x54313120321043a85397319732a4915471542154749243829562a452a34292a1a961324082a993a843a84296927672a5a1656184985491549562a34292a1a7917691a9619561405186a985a94296927674957195a165769461849864915443729562a45292a1a9615061745186a982a6749642969276a265a16571656184986495648654765491546152954292a1a961956131203210
private theorem box36647_8_gram373_checked : box36647_8_gram373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram371_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram373_run (by decide +kernel)

def box36647_8_gram371 : Tree 11 := .split 35 0x86a9618498643120321086a92154a96131204296618486548254615292a1a9614251854181a96184a964915421546152425181a921a942a6a4969276a9649864956486547654 5 6 (109726581454583) box36647_8_gram372 box36647_8_gram373
private theorem box36647_8_gram371_checked : box36647_8_gram371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram370_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram371_run box36647_8_gram371_left_eq box36647_8_gram371_right_eq box36647_8_gram372_checked box36647_8_gram373_checked

private def box36647_8_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram370_right.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a452425121a942a69276a465a964986495647654))).map Grid.toRows)
private def box36647_8_gram374_run0 : Option (Grid 11) := box36647_8_gram374_run0Rows.map Grid.ofRows
private theorem box36647_8_gram374_run0_eq : (box36647_8_gram370_right.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a452425121a942a69276a465a964986495647654)) = box36647_8_gram374_run0 := by decide +kernel

private def box36647_8_gram374_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run0.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a4524251))).map Grid.toRows)
private def box36647_8_gram374_run8 : Option (Grid 11) := box36647_8_gram374_run8Rows.map Grid.ofRows
private theorem box36647_8_gram374_run8_eq : (box36647_8_gram374_run0.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a4524251)) = box36647_8_gram374_run8 := by decide +kernel

private def box36647_8_gram374_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run8.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a4626152))).map Grid.toRows)
private def box36647_8_gram374_run16 : Option (Grid 11) := box36647_8_gram374_run16Rows.map Grid.ofRows
private theorem box36647_8_gram374_run16_eq : (box36647_8_gram374_run8.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a4626152)) = box36647_8_gram374_run16 := by decide +kernel

private def box36647_8_gram374_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run16.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164))).map Grid.toRows)
private def box36647_8_gram374_run24 : Option (Grid 11) := box36647_8_gram374_run24Rows.map Grid.ofRows
private theorem box36647_8_gram374_run24_eq : (box36647_8_gram374_run16.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164)) = box36647_8_gram374_run24 := by decide +kernel

private def box36647_8_gram374_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run24.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1))).map Grid.toRows)
private def box36647_8_gram374_run32 : Option (Grid 11) := box36647_8_gram374_run32Rows.map Grid.ofRows
private theorem box36647_8_gram374_run32_eq : (box36647_8_gram374_run24.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1)) = box36647_8_gram374_run32 := by decide +kernel

private def box36647_8_gram374_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run32.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a2659164))).map Grid.toRows)
private def box36647_8_gram374_run40 : Option (Grid 11) := box36647_8_gram374_run40Rows.map Grid.ofRows
private theorem box36647_8_gram374_run40_eq : (box36647_8_gram374_run32.bind (run row36647Orientation.signs 8 0x3120321032973197927676a572a5a7957195a2659164)) = box36647_8_gram374_run40 := by decide +kernel

private def box36647_8_gram374_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram374_run40.bind (run row36647Orientation.signs 3 0x312032103297))).map Grid.toRows)
private def box36647_8_gram374_run48 : Option (Grid 11) := box36647_8_gram374_run48Rows.map Grid.ofRows
private theorem box36647_8_gram374_run48_eq : (box36647_8_gram374_run40.bind (run row36647Orientation.signs 3 0x312032103297)) = box36647_8_gram374_run48 := by decide +kernel

private theorem box36647_8_gram374_run : box36647_8_gram370_right.bind (run row36647Orientation.signs 51 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a452425121a942a69276a465a964986495647654) = box36647_8_gram374_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a452425121a942a69276a465a964986495647654 box36647_8_gram374_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a4524251 box36647_8_gram374_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a4626152 box36647_8_gram374_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164 box36647_8_gram374_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1 box36647_8_gram374_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x3120321032973197927676a572a5a7957195a2659164 box36647_8_gram374_run40_eq (box36647_8_gram374_run48_eq))))))

def box36647_8_gram374 : Tree 11 := .close 51 0x3120321032973197927676a572a5a7957195a265916491542154a792956264526152654293a1a791a961312032104296a16592649164715461546542429692a46184a46261524251312081a9a96491542154a452425121a942a69276a465a964986495647654
private theorem box36647_8_gram374_checked : box36647_8_gram374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram370_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram374_run (by decide +kernel)

def box36647_8_gram370 : Tree 11 := .split 3 0x9154a4659564 4 6 (-185463671228635) box36647_8_gram371 box36647_8_gram374
private theorem box36647_8_gram370_checked : box36647_8_gram370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram364_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram370_run box36647_8_gram370_left_eq box36647_8_gram370_right_eq box36647_8_gram371_checked box36647_8_gram374_checked

def box36647_8_gram364 : Tree 11 := .split 1 0xa265 4 5 (84480884863232) box36647_8_gram365 box36647_8_gram370
private theorem box36647_8_gram364_checked : box36647_8_gram364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram363_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram364_run box36647_8_gram364_left_eq box36647_8_gram364_right_eq box36647_8_gram365_checked box36647_8_gram370_checked

private def box36647_8_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram363_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1425121a9a96491549276a465a26595647652))).map Grid.toRows)
private def box36647_8_gram375_run0 : Option (Grid 11) := box36647_8_gram375_run0Rows.map Grid.ofRows
private theorem box36647_8_gram375_run0_eq : (box36647_8_gram363_right.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1425121a9a96491549276a465a26595647652)) = box36647_8_gram375_run0 := by decide +kernel

private def box36647_8_gram375_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram375_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251))).map Grid.toRows)
private def box36647_8_gram375_run8 : Option (Grid 11) := box36647_8_gram375_run8Rows.map Grid.ofRows
private theorem box36647_8_gram375_run8_eq : (box36647_8_gram375_run0.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251)) = box36647_8_gram375_run8 := by decide +kernel

private def box36647_8_gram375_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram375_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a452))).map Grid.toRows)
private def box36647_8_gram375_run16 : Option (Grid 11) := box36647_8_gram375_run16Rows.map Grid.ofRows
private theorem box36647_8_gram375_run16_eq : (box36647_8_gram375_run8.bind (run row36647Orientation.signs 8 0x21a94296a964a45292a1425121a94296a964a452)) = box36647_8_gram375_run16 := by decide +kernel

private def box36647_8_gram375_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram375_run16.bind (run row36647Orientation.signs 2 0x21a94296))).map Grid.toRows)
private def box36647_8_gram375_run24 : Option (Grid 11) := box36647_8_gram375_run24Rows.map Grid.ofRows
private theorem box36647_8_gram375_run24_eq : (box36647_8_gram375_run16.bind (run row36647Orientation.signs 2 0x21a94296)) = box36647_8_gram375_run24 := by decide +kernel

private theorem box36647_8_gram375_run : box36647_8_gram363_right.bind (run row36647Orientation.signs 26 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1425121a9a96491549276a465a26595647652) = box36647_8_gram375_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1425121a9a96491549276a465a26595647652 box36647_8_gram375_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251 box36647_8_gram375_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x21a94296a964a45292a1425121a94296a964a452 box36647_8_gram375_run16_eq (box36647_8_gram375_run24_eq)))

private def box36647_8_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram375_run24 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram375_left : Option (Grid 11) := box36647_8_gram375_leftRows.map Grid.ofRows
private theorem box36647_8_gram375_left_eq : splitChild? row36647Orientation.signs box36647_8_gram375_run24 0 0 4 5 (84480884863232) false = box36647_8_gram375_left := by decide +kernel

private def box36647_8_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram375_run24 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram375_right : Option (Grid 11) := box36647_8_gram375_rightRows.map Grid.ofRows
private theorem box36647_8_gram375_right_eq : splitChild? row36647Orientation.signs box36647_8_gram375_run24 0 0 4 5 (84480884863232) true = box36647_8_gram375_right := by decide +kernel

private def box36647_8_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram375_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1425182a6a964986495642154a4524251))).map Grid.toRows)
private def box36647_8_gram376_run0 : Option (Grid 11) := box36647_8_gram376_run0Rows.map Grid.ofRows
private theorem box36647_8_gram376_run0_eq : (box36647_8_gram375_left.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1425182a6a964986495642154a4524251)) = box36647_8_gram376_run0 := by decide +kernel

private def box36647_8_gram376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1))).map Grid.toRows)
private def box36647_8_gram376_run8 : Option (Grid 11) := box36647_8_gram376_run8Rows.map Grid.ofRows
private theorem box36647_8_gram376_run8_eq : (box36647_8_gram376_run0.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1)) = box36647_8_gram376_run8 := by decide +kernel

private def box36647_8_gram376_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a94296915421549562))).map Grid.toRows)
private def box36647_8_gram376_run16 : Option (Grid 11) := box36647_8_gram376_run16Rows.map Grid.ofRows
private theorem box36647_8_gram376_run16_eq : (box36647_8_gram376_run8.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a94296915421549562)) = box36647_8_gram376_run16 := by decide +kernel

private def box36647_8_gram376_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a9615061))).map Grid.toRows)
private def box36647_8_gram376_run24 : Option (Grid 11) := box36647_8_gram376_run24Rows.map Grid.ofRows
private theorem box36647_8_gram376_run24_eq : (box36647_8_gram376_run16.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a9615061)) = box36647_8_gram376_run24 := by decide +kernel

private def box36647_8_gram376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a9614296))).map Grid.toRows)
private def box36647_8_gram376_run32 : Option (Grid 11) := box36647_8_gram376_run32Rows.map Grid.ofRows
private theorem box36647_8_gram376_run32_eq : (box36647_8_gram376_run24.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a9614296)) = box36647_8_gram376_run32 := by decide +kernel

private def box36647_8_gram376_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a961))).map Grid.toRows)
private def box36647_8_gram376_run40 : Option (Grid 11) := box36647_8_gram376_run40Rows.map Grid.ofRows
private theorem box36647_8_gram376_run40_eq : (box36647_8_gram376_run32.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a961)) = box36647_8_gram376_run40 := by decide +kernel

private def box36647_8_gram376_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a9))).map Grid.toRows)
private def box36647_8_gram376_run48 : Option (Grid 11) := box36647_8_gram376_run48Rows.map Grid.ofRows
private theorem box36647_8_gram376_run48_eq : (box36647_8_gram376_run40.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a9)) = box36647_8_gram376_run48 := by decide +kernel

private def box36647_8_gram376_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a9429692769854))).map Grid.toRows)
private def box36647_8_gram376_run56 : Option (Grid 11) := box36647_8_gram376_run56Rows.map Grid.ofRows
private theorem box36647_8_gram376_run56_eq : (box36647_8_gram376_run48.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a9429692769854)) = box36647_8_gram376_run56 := by decide +kernel

private def box36647_8_gram376_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a942967165985491549562))).map Grid.toRows)
private def box36647_8_gram376_run64 : Option (Grid 11) := box36647_8_gram376_run64Rows.map Grid.ofRows
private theorem box36647_8_gram376_run64_eq : (box36647_8_gram376_run56.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a942967165985491549562)) = box36647_8_gram376_run64 := by decide +kernel

private def box36647_8_gram376_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run64.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120))).map Grid.toRows)
private def box36647_8_gram376_run72 : Option (Grid 11) := box36647_8_gram376_run72Rows.map Grid.ofRows
private theorem box36647_8_gram376_run72_eq : (box36647_8_gram376_run64.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120)) = box36647_8_gram376_run72 := by decide +kernel

private def box36647_8_gram376_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run72.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a39293824372))).map Grid.toRows)
private def box36647_8_gram376_run80 : Option (Grid 11) := box36647_8_gram376_run80Rows.map Grid.ofRows
private theorem box36647_8_gram376_run80_eq : (box36647_8_gram376_run72.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a39293824372)) = box36647_8_gram376_run80 := by decide +kernel

private def box36647_8_gram376_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run80.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a942969276))).map Grid.toRows)
private def box36647_8_gram376_run88 : Option (Grid 11) := box36647_8_gram376_run88Rows.map Grid.ofRows
private theorem box36647_8_gram376_run88_eq : (box36647_8_gram376_run80.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a942969276)) = box36647_8_gram376_run88 := by decide +kernel

private def box36647_8_gram376_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run88.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154))).map Grid.toRows)
private def box36647_8_gram376_run96 : Option (Grid 11) := box36647_8_gram376_run96Rows.map Grid.ofRows
private theorem box36647_8_gram376_run96_eq : (box36647_8_gram376_run88.bind (run row36647Orientation.signs 8 0x21a0a120a210a083a342321043a831848154)) = box36647_8_gram376_run96 := by decide +kernel

private def box36647_8_gram376_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram376_run96.bind (run row36647Orientation.signs 1 0x21a0))).map Grid.toRows)
private def box36647_8_gram376_run104 : Option (Grid 11) := box36647_8_gram376_run104Rows.map Grid.ofRows
private theorem box36647_8_gram376_run104_eq : (box36647_8_gram376_run96.bind (run row36647Orientation.signs 1 0x21a0)) = box36647_8_gram376_run104 := by decide +kernel

private theorem box36647_8_gram376_run : box36647_8_gram375_left.bind (run row36647Orientation.signs 105 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1425182a6a964986495642154a4524251) = box36647_8_gram376_run104 :=
  run_from_eq row36647Orientation.signs 8 97 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1425182a6a964986495642154a4524251 box36647_8_gram376_run0_eq (run_from_eq row36647Orientation.signs 8 89 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1 box36647_8_gram376_run8_eq (run_from_eq row36647Orientation.signs 8 81 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a94296915421549562 box36647_8_gram376_run16_eq (run_from_eq row36647Orientation.signs 8 73 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a9615061 box36647_8_gram376_run24_eq (run_from_eq row36647Orientation.signs 8 65 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a9614296 box36647_8_gram376_run32_eq (run_from_eq row36647Orientation.signs 8 57 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a961 box36647_8_gram376_run40_eq (run_from_eq row36647Orientation.signs 8 49 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a9 box36647_8_gram376_run48_eq (run_from_eq row36647Orientation.signs 8 41 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a9429692769854 box36647_8_gram376_run56_eq (run_from_eq row36647Orientation.signs 8 33 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a942967165985491549562 box36647_8_gram376_run64_eq (run_from_eq row36647Orientation.signs 8 25 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120 box36647_8_gram376_run72_eq (run_from_eq row36647Orientation.signs 8 17 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a39293824372 box36647_8_gram376_run80_eq (run_from_eq row36647Orientation.signs 8 9 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a942969276 box36647_8_gram376_run88_eq (run_from_eq row36647Orientation.signs 8 1 0x21a0a120a210a083a342321043a831848154 box36647_8_gram376_run96_eq (box36647_8_gram376_run104_eq)))))))))))))

def box36647_8_gram376 : Tree 11 := .close 105 0x21a0a120a210a083a342321043a831848154a3428041a0213120321085a9429692763184815421547692a492a392938243729562a45292a1a9617451405150213120321085a982a9429671659854915495626152954292a1a96185a942969276985491542154956292a1a9613120321085a942969154956261529842954292a1a9619154215476929562615292a1a96142969154215495626152a05292a1a96150615021312082a981a9429691542154956292a1a9614296825491546152854292a1425182a6a964986495642154a4524251
private theorem box36647_8_gram376_checked : box36647_8_gram376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram375_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram376_run (by decide +kernel)

private def box36647_8_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram375_right.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4a96498649564865491542154a4524251))).map Grid.toRows)
private def box36647_8_gram377_run0 : Option (Grid 11) := box36647_8_gram377_run0Rows.map Grid.ofRows
private theorem box36647_8_gram377_run0_eq : (box36647_8_gram375_right.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4a96498649564865491542154a4524251)) = box36647_8_gram377_run0 := by decide +kernel

private def box36647_8_gram377_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run0.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4))).map Grid.toRows)
private def box36647_8_gram377_run8 : Option (Grid 11) := box36647_8_gram377_run8Rows.map Grid.ofRows
private theorem box36647_8_gram377_run8_eq : (box36647_8_gram377_run0.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4)) = box36647_8_gram377_run8 := by decide +kernel

private def box36647_8_gram377_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run8.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a452))).map Grid.toRows)
private def box36647_8_gram377_run16 : Option (Grid 11) := box36647_8_gram377_run16Rows.map Grid.ofRows
private theorem box36647_8_gram377_run16_eq : (box36647_8_gram377_run8.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a452)) = box36647_8_gram377_run16 := by decide +kernel

private def box36647_8_gram377_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run16.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296))).map Grid.toRows)
private def box36647_8_gram377_run24 : Option (Grid 11) := box36647_8_gram377_run24Rows.map Grid.ofRows
private theorem box36647_8_gram377_run24_eq : (box36647_8_gram377_run16.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296)) = box36647_8_gram377_run24 := by decide +kernel

private def box36647_8_gram377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run24.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562))).map Grid.toRows)
private def box36647_8_gram377_run32 : Option (Grid 11) := box36647_8_gram377_run32Rows.map Grid.ofRows
private theorem box36647_8_gram377_run32_eq : (box36647_8_gram377_run24.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562)) = box36647_8_gram377_run32 := by decide +kernel

private def box36647_8_gram377_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run32.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a94296))).map Grid.toRows)
private def box36647_8_gram377_run40 : Option (Grid 11) := box36647_8_gram377_run40Rows.map Grid.ofRows
private theorem box36647_8_gram377_run40_eq : (box36647_8_gram377_run32.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a94296)) = box36647_8_gram377_run40 := by decide +kernel

private def box36647_8_gram377_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run40.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a45261529842))).map Grid.toRows)
private def box36647_8_gram377_run48 : Option (Grid 11) := box36647_8_gram377_run48Rows.map Grid.ofRows
private theorem box36647_8_gram377_run48_eq : (box36647_8_gram377_run40.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a45261529842)) = box36647_8_gram377_run48 := by decide +kernel

private def box36647_8_gram377_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run48.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195))).map Grid.toRows)
private def box36647_8_gram377_run56 : Option (Grid 11) := box36647_8_gram377_run56Rows.map Grid.ofRows
private theorem box36647_8_gram377_run56_eq : (box36647_8_gram377_run48.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195)) = box36647_8_gram377_run56 := by decide +kernel

private def box36647_8_gram377_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run56.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a961))).map Grid.toRows)
private def box36647_8_gram377_run64 : Option (Grid 11) := box36647_8_gram377_run64Rows.map Grid.ofRows
private theorem box36647_8_gram377_run64_eq : (box36647_8_gram377_run56.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a961)) = box36647_8_gram377_run64 := by decide +kernel

private def box36647_8_gram377_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run64.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a4924382))).map Grid.toRows)
private def box36647_8_gram377_run72 : Option (Grid 11) := box36647_8_gram377_run72Rows.map Grid.ofRows
private theorem box36647_8_gram377_run72_eq : (box36647_8_gram377_run64.bind (run row36647Orientation.signs 8 0x93759573954293a1a96153413120321043a853974296927632a49154a4924382)) = box36647_8_gram377_run72 := by decide +kernel

private def box36647_8_gram377_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram377_run72.bind (run row36647Orientation.signs 8 0x93759573954293a1a961534131203210))).map Grid.toRows)
private def box36647_8_gram377_run80 : Option (Grid 11) := box36647_8_gram377_run80Rows.map Grid.ofRows
private theorem box36647_8_gram377_run80_eq : (box36647_8_gram377_run72.bind (run row36647Orientation.signs 8 0x93759573954293a1a961534131203210)) = box36647_8_gram377_run80 := by decide +kernel

private theorem box36647_8_gram377_run : box36647_8_gram375_right.bind (run row36647Orientation.signs 88 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4a96498649564865491542154a4524251) = box36647_8_gram377_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4a96498649564865491542154a4524251 box36647_8_gram377_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4 box36647_8_gram377_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a452 box36647_8_gram377_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296 box36647_8_gram377_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562 box36647_8_gram377_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a94296 box36647_8_gram377_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a45261529842 box36647_8_gram377_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195 box36647_8_gram377_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a961 box36647_8_gram377_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x93759573954293a1a96153413120321043a853974296927632a49154a4924382 box36647_8_gram377_run72_eq (box36647_8_gram377_run80_eq))))))))))

def box36647_8_gram377 : Tree 11 := .close 88 0x93759573954293a1a96153413120321043a853974296927632a49154a49243829562a45261529542a34292a17691a9613120321082a993a843a8429692767195915421547692a4929562a452615298429542a34292a1a9613120321082a9429692766184915481542154769243729562a4526152954292a1a961312081a94296927692a476946184825491542154a4526152425181a985a682a64296746592a4a96498649564865491542154a4524251
private theorem box36647_8_gram377_checked : box36647_8_gram377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram375_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram377_run (by decide +kernel)

def box36647_8_gram375 : Tree 11 := .split 26 0x21a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1425121a9a96491549276a465a26595647652 4 5 (84480884863232) box36647_8_gram376 box36647_8_gram377
private theorem box36647_8_gram375_checked : box36647_8_gram375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram363_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram375_run box36647_8_gram375_left_eq box36647_8_gram375_right_eq box36647_8_gram376_checked box36647_8_gram377_checked

def box36647_8_gram363 : Tree 11 := .split 2 0xa4968694 5 6 (122349429750258) box36647_8_gram364 box36647_8_gram375
private theorem box36647_8_gram363_checked : box36647_8_gram363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram362_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram363_run box36647_8_gram363_left_eq box36647_8_gram363_right_eq box36647_8_gram364_checked box36647_8_gram375_checked

private theorem box36647_8_gram378_run : box36647_8_gram362_right.bind (run row36647Orientation.signs 0 0x0) = box36647_8_gram362_right :=
  run_from_zero row36647Orientation.signs 0 box36647_8_gram362_right

private def box36647_8_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram362_right 0 0 5 6 (122349429750258) false).map Grid.toRows)
private def box36647_8_gram378_left : Option (Grid 11) := box36647_8_gram378_leftRows.map Grid.ofRows
private theorem box36647_8_gram378_left_eq : splitChild? row36647Orientation.signs box36647_8_gram362_right 0 0 5 6 (122349429750258) false = box36647_8_gram378_left := by decide +kernel

private def box36647_8_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram362_right 0 0 5 6 (122349429750258) true).map Grid.toRows)
private def box36647_8_gram378_right : Option (Grid 11) := box36647_8_gram378_rightRows.map Grid.ofRows
private theorem box36647_8_gram378_right_eq : splitChild? row36647Orientation.signs box36647_8_gram362_right 0 0 5 6 (122349429750258) true = box36647_8_gram378_right := by decide +kernel

private def box36647_8_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram378_left.bind (run row36647Orientation.signs 8 0x21a942a6a964a45242a6a465a452425121a6426561949154615242a6a2659564))).map Grid.toRows)
private def box36647_8_gram379_run0 : Option (Grid 11) := box36647_8_gram379_run0Rows.map Grid.ofRows
private theorem box36647_8_gram379_run0_eq : (box36647_8_gram378_left.bind (run row36647Orientation.signs 8 0x21a942a6a964a45242a6a465a452425121a6426561949154615242a6a2659564)) = box36647_8_gram379_run0 := by decide +kernel

private def box36647_8_gram379_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram379_run0.bind (run row36647Orientation.signs 8 0x21a942a6a964a45242a6a465a4524251))).map Grid.toRows)
private def box36647_8_gram379_run8 : Option (Grid 11) := box36647_8_gram379_run8Rows.map Grid.ofRows
private theorem box36647_8_gram379_run8_eq : (box36647_8_gram379_run0.bind (run row36647Orientation.signs 8 0x21a942a6a964a45242a6a465a4524251)) = box36647_8_gram379_run8 := by decide +kernel

private theorem box36647_8_gram379_run : box36647_8_gram378_left.bind (run row36647Orientation.signs 16 0x21a942a6a964a45242a6a465a452425121a6426561949154615242a6a2659564) = box36647_8_gram379_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x21a942a6a964a45242a6a465a452425121a6426561949154615242a6a2659564 box36647_8_gram379_run0_eq (box36647_8_gram379_run8_eq)

private def box36647_8_gram379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram379_run8 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram379_left : Option (Grid 11) := box36647_8_gram379_leftRows.map Grid.ofRows
private theorem box36647_8_gram379_left_eq : splitChild? row36647Orientation.signs box36647_8_gram379_run8 0 0 4 5 (84480884863232) false = box36647_8_gram379_left := by decide +kernel

private def box36647_8_gram379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram379_run8 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram379_right : Option (Grid 11) := box36647_8_gram379_rightRows.map Grid.ofRows
private theorem box36647_8_gram379_right_eq : splitChild? row36647Orientation.signs box36647_8_gram379_run8 0 0 4 5 (84480884863232) true = box36647_8_gram379_right := by decide +kernel

private def box36647_8_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram379_left.bind (run row36647Orientation.signs 8 0x425142a621a6a46561949154a452645265424251))).map Grid.toRows)
private def box36647_8_gram380_run0 : Option (Grid 11) := box36647_8_gram380_run0Rows.map Grid.ofRows
private theorem box36647_8_gram380_run0_eq : (box36647_8_gram379_left.bind (run row36647Orientation.signs 8 0x425142a621a6a46561949154a452645265424251)) = box36647_8_gram380_run0 := by decide +kernel

private def box36647_8_gram380_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram380_run0.bind (run row36647Orientation.signs 2 0x425142a6))).map Grid.toRows)
private def box36647_8_gram380_run8 : Option (Grid 11) := box36647_8_gram380_run8Rows.map Grid.ofRows
private theorem box36647_8_gram380_run8_eq : (box36647_8_gram380_run0.bind (run row36647Orientation.signs 2 0x425142a6)) = box36647_8_gram380_run8 := by decide +kernel

private theorem box36647_8_gram380_run : box36647_8_gram379_left.bind (run row36647Orientation.signs 10 0x425142a621a6a46561949154a452645265424251) = box36647_8_gram380_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x425142a621a6a46561949154a452645265424251 box36647_8_gram380_run0_eq (box36647_8_gram380_run8_eq)

def box36647_8_gram380 : Tree 11 := .close 10 0x425142a621a6a46561949154a452645265424251
private theorem box36647_8_gram380_checked : box36647_8_gram380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram379_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram380_run (by decide +kernel)

private def box36647_8_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram379_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154))).map Grid.toRows)
private def box36647_8_gram381_run0 : Option (Grid 11) := box36647_8_gram381_run0Rows.map Grid.ofRows
private theorem box36647_8_gram381_run0_eq : (box36647_8_gram379_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154)) = box36647_8_gram381_run0 := by decide +kernel

private theorem box36647_8_gram381_run : box36647_8_gram379_right.bind (run row36647Orientation.signs 5 0x6542425121a661949154) = box36647_8_gram381_run0 :=
  box36647_8_gram381_run0_eq

def box36647_8_gram381 : Tree 11 := .close 5 0x6542425121a661949154
private theorem box36647_8_gram381_checked : box36647_8_gram381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram379_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram381_run (by decide +kernel)

def box36647_8_gram379 : Tree 11 := .split 16 0x21a942a6a964a45242a6a465a452425121a6426561949154615242a6a2659564 4 5 (84480884863232) box36647_8_gram380 box36647_8_gram381
private theorem box36647_8_gram379_checked : box36647_8_gram379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram378_left = true :=
  Tree.checkToFrom_split_eq box36647_8_gram379_run box36647_8_gram379_left_eq box36647_8_gram379_right_eq box36647_8_gram380_checked box36647_8_gram381_checked

private def box36647_8_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram378_right.bind (run row36647Orientation.signs 8 0x429692a1a9649154a4526152425142a621a5a2659564))).map Grid.toRows)
private def box36647_8_gram382_run0 : Option (Grid 11) := box36647_8_gram382_run0Rows.map Grid.ofRows
private theorem box36647_8_gram382_run0_eq : (box36647_8_gram378_right.bind (run row36647Orientation.signs 8 0x429692a1a9649154a4526152425142a621a5a2659564)) = box36647_8_gram382_run0 := by decide +kernel

private def box36647_8_gram382_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram382_run0.bind (run row36647Orientation.signs 3 0x429692a1a964))).map Grid.toRows)
private def box36647_8_gram382_run8 : Option (Grid 11) := box36647_8_gram382_run8Rows.map Grid.ofRows
private theorem box36647_8_gram382_run8_eq : (box36647_8_gram382_run0.bind (run row36647Orientation.signs 3 0x429692a1a964)) = box36647_8_gram382_run8 := by decide +kernel

private theorem box36647_8_gram382_run : box36647_8_gram378_right.bind (run row36647Orientation.signs 11 0x429692a1a9649154a4526152425142a621a5a2659564) = box36647_8_gram382_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x429692a1a9649154a4526152425142a621a5a2659564 box36647_8_gram382_run0_eq (box36647_8_gram382_run8_eq)

private def box36647_8_gram382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram382_run8 0 0 4 5 (84480884863232) false).map Grid.toRows)
private def box36647_8_gram382_left : Option (Grid 11) := box36647_8_gram382_leftRows.map Grid.ofRows
private theorem box36647_8_gram382_left_eq : splitChild? row36647Orientation.signs box36647_8_gram382_run8 0 0 4 5 (84480884863232) false = box36647_8_gram382_left := by decide +kernel

private def box36647_8_gram382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_8_gram382_run8 0 0 4 5 (84480884863232) true).map Grid.toRows)
private def box36647_8_gram382_right : Option (Grid 11) := box36647_8_gram382_rightRows.map Grid.ofRows
private theorem box36647_8_gram382_right_eq : splitChild? row36647Orientation.signs box36647_8_gram382_run8 0 0 4 5 (84480884863232) true = box36647_8_gram382_right := by decide +kernel

private def box36647_8_gram383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram382_left.bind (run row36647Orientation.signs 8 0x96424296927692a4a964a4627652a4526452425121a9429692a1a9616194a9649154a4524251))).map Grid.toRows)
private def box36647_8_gram383_run0 : Option (Grid 11) := box36647_8_gram383_run0Rows.map Grid.ofRows
private theorem box36647_8_gram383_run0_eq : (box36647_8_gram382_left.bind (run row36647Orientation.signs 8 0x96424296927692a4a964a4627652a4526452425121a9429692a1a9616194a9649154a4524251)) = box36647_8_gram383_run0 := by decide +kernel

private def box36647_8_gram383_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram383_run0.bind (run row36647Orientation.signs 8 0x96424296927692a4a964a4627652a4526452425121a9))).map Grid.toRows)
private def box36647_8_gram383_run8 : Option (Grid 11) := box36647_8_gram383_run8Rows.map Grid.ofRows
private theorem box36647_8_gram383_run8_eq : (box36647_8_gram383_run0.bind (run row36647Orientation.signs 8 0x96424296927692a4a964a4627652a4526452425121a9)) = box36647_8_gram383_run8 := by decide +kernel

private def box36647_8_gram383_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram383_run8.bind (run row36647Orientation.signs 3 0x964242969276))).map Grid.toRows)
private def box36647_8_gram383_run16 : Option (Grid 11) := box36647_8_gram383_run16Rows.map Grid.ofRows
private theorem box36647_8_gram383_run16_eq : (box36647_8_gram383_run8.bind (run row36647Orientation.signs 3 0x964242969276)) = box36647_8_gram383_run16 := by decide +kernel

private theorem box36647_8_gram383_run : box36647_8_gram382_left.bind (run row36647Orientation.signs 19 0x96424296927692a4a964a4627652a4526452425121a9429692a1a9616194a9649154a4524251) = box36647_8_gram383_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x96424296927692a4a964a4627652a4526452425121a9429692a1a9616194a9649154a4524251 box36647_8_gram383_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x96424296927692a4a964a4627652a4526452425121a9 box36647_8_gram383_run8_eq (box36647_8_gram383_run16_eq))

def box36647_8_gram383 : Tree 11 := .close 19 0x96424296927692a4a964a4627652a4526452425121a9429692a1a9616194a9649154a4524251
private theorem box36647_8_gram383_checked : box36647_8_gram383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram382_left = true :=
  Tree.checkToFrom_close_eq box36647_8_gram383_run (by decide +kernel)

private def box36647_8_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram382_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194915492a1a9616194a96495649154a452))).map Grid.toRows)
private def box36647_8_gram384_run0 : Option (Grid 11) := box36647_8_gram384_run0Rows.map Grid.ofRows
private theorem box36647_8_gram384_run0_eq : (box36647_8_gram382_right.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194915492a1a9616194a96495649154a452)) = box36647_8_gram384_run0 := by decide +kernel

private def box36647_8_gram384_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_8_gram384_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194))).map Grid.toRows)
private def box36647_8_gram384_run8 : Option (Grid 11) := box36647_8_gram384_run8Rows.map Grid.ofRows
private theorem box36647_8_gram384_run8_eq : (box36647_8_gram384_run0.bind (run row36647Orientation.signs 8 0x4296926492a1a961425121a942966194)) = box36647_8_gram384_run8 := by decide +kernel

private theorem box36647_8_gram384_run : box36647_8_gram382_right.bind (run row36647Orientation.signs 16 0x4296926492a1a961425121a942966194915492a1a9616194a96495649154a452) = box36647_8_gram384_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4296926492a1a961425121a942966194915492a1a9616194a96495649154a452 box36647_8_gram384_run0_eq (box36647_8_gram384_run8_eq)

def box36647_8_gram384 : Tree 11 := .close 16 0x4296926492a1a961425121a942966194915492a1a9616194a96495649154a452
private theorem box36647_8_gram384_checked : box36647_8_gram384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram382_right = true :=
  Tree.checkToFrom_close_eq box36647_8_gram384_run (by decide +kernel)

def box36647_8_gram382 : Tree 11 := .split 11 0x429692a1a9649154a4526152425142a621a5a2659564 4 5 (84480884863232) box36647_8_gram383 box36647_8_gram384
private theorem box36647_8_gram382_checked : box36647_8_gram382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram378_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram382_run box36647_8_gram382_left_eq box36647_8_gram382_right_eq box36647_8_gram383_checked box36647_8_gram384_checked

def box36647_8_gram378 : Tree 11 := .split 0 0x0 5 6 (122349429750258) box36647_8_gram379 box36647_8_gram382
private theorem box36647_8_gram378_checked : box36647_8_gram378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram362_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram378_run box36647_8_gram378_left_eq box36647_8_gram378_right_eq box36647_8_gram379_checked box36647_8_gram382_checked

def box36647_8_gram362 : Tree 11 := .split 0 0x0 4 6 (-172840822932960) box36647_8_gram363 box36647_8_gram378
theorem box36647_8_gram362_checked : box36647_8_gram362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_8_gram330_right = true :=
  Tree.checkToFrom_split_eq box36647_8_gram362_run box36647_8_gram362_left_eq box36647_8_gram362_right_eq box36647_8_gram363_checked box36647_8_gram378_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
