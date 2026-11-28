module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram629_right.bind (run row30328Orientation.signs 20 0xb1a5a1b071a563726072b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b0a7a0b572502150))).map Grid.toRows)
private def box30328_29_gram639_run0 : Option (Grid 12) := box30328_29_gram639_run0Rows.map Grid.ofRows
private theorem box30328_29_gram639_run0_eq : (box30328_29_gram629_right.bind (run row30328Orientation.signs 20 0xb1a5a1b071a563726072b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b0a7a0b572502150)) = box30328_29_gram639_run0 := by decide +kernel

private theorem box30328_29_gram639_run : box30328_29_gram629_right.bind (run row30328Orientation.signs 20 0xb1a5a1b071a563726072b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b0a7a0b572502150) = box30328_29_gram639_run0 :=
  box30328_29_gram639_run0_eq

private def box30328_29_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram639_run0 0 0 0 7 (85577842500922) false).map Grid.toRows)
private def box30328_29_gram639_left : Option (Grid 12) := box30328_29_gram639_leftRows.map Grid.ofRows
private theorem box30328_29_gram639_left_eq : splitChild? row30328Orientation.signs box30328_29_gram639_run0 0 0 0 7 (85577842500922) false = box30328_29_gram639_left := by decide +kernel

private def box30328_29_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram639_run0 0 0 0 7 (85577842500922) true).map Grid.toRows)
private def box30328_29_gram639_right : Option (Grid 12) := box30328_29_gram639_rightRows.map Grid.ofRows
private theorem box30328_29_gram639_right_eq : splitChild? row30328Orientation.signs box30328_29_gram639_run0 0 0 0 7 (85577842500922) true = box30328_29_gram639_right := by decide +kernel

private def box30328_29_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram639_left.bind (run row30328Orientation.signs 32 0x63b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b37686736370b3a5b1a571a587536072a1b0a37053707250))).map Grid.toRows)
private def box30328_29_gram640_run0 : Option (Grid 12) := box30328_29_gram640_run0Rows.map Grid.ofRows
private theorem box30328_29_gram640_run0_eq : (box30328_29_gram639_left.bind (run row30328Orientation.signs 32 0x63b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b37686736370b3a5b1a571a587536072a1b0a37053707250)) = box30328_29_gram640_run0 := by decide +kernel

private def box30328_29_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram640_run0.bind (run row30328Orientation.signs 8 0x63b8b376867363b8b376867363b8b376))).map Grid.toRows)
private def box30328_29_gram640_run32 : Option (Grid 12) := box30328_29_gram640_run32Rows.map Grid.ofRows
private theorem box30328_29_gram640_run32_eq : (box30328_29_gram640_run0.bind (run row30328Orientation.signs 8 0x63b8b376867363b8b376867363b8b376)) = box30328_29_gram640_run32 := by decide +kernel

private theorem box30328_29_gram640_run : box30328_29_gram639_left.bind (run row30328Orientation.signs 40 0x63b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b37686736370b3a5b1a571a587536072a1b0a37053707250) = box30328_29_gram640_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x63b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b37686736370b3a5b1a571a587536072a1b0a37053707250 box30328_29_gram640_run0_eq (box30328_29_gram640_run32_eq)

private def box30328_29_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram640_run32 0 0 5 7 (-139431499210143) false).map Grid.toRows)
private def box30328_29_gram640_left : Option (Grid 12) := box30328_29_gram640_leftRows.map Grid.ofRows
private theorem box30328_29_gram640_left_eq : splitChild? row30328Orientation.signs box30328_29_gram640_run32 0 0 5 7 (-139431499210143) false = box30328_29_gram640_left := by decide +kernel

private def box30328_29_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram640_run32 0 0 5 7 (-139431499210143) true).map Grid.toRows)
private def box30328_29_gram640_right : Option (Grid 12) := box30328_29_gram640_rightRows.map Grid.ofRows
private theorem box30328_29_gram640_right_eq : splitChild? row30328Orientation.signs box30328_29_gram640_run32 0 0 5 7 (-139431499210143) true = box30328_29_gram640_right := by decide +kernel

private def box30328_29_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram640_left.bind (run row30328Orientation.signs 32 0x65838573876387326532637087307630531063b882b686736073b3a280a26572a372607263703270317063b8a8b782b6a2b572b5b3a571a5ba75b275a175867382738073875331726072b352b2715370327072507150))).map Grid.toRows)
private def box30328_29_gram641_run0 : Option (Grid 12) := box30328_29_gram641_run0Rows.map Grid.ofRows
private theorem box30328_29_gram641_run0_eq : (box30328_29_gram640_left.bind (run row30328Orientation.signs 32 0x65838573876387326532637087307630531063b882b686736073b3a280a26572a372607263703270317063b8a8b782b6a2b572b5b3a571a5ba75b275a175867382738073875331726072b352b2715370327072507150)) = box30328_29_gram641_run0 := by decide +kernel

private def box30328_29_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram641_run0.bind (run row30328Orientation.signs 11 0x65838573876387326532637087307630531063b882b6))).map Grid.toRows)
private def box30328_29_gram641_run32 : Option (Grid 12) := box30328_29_gram641_run32Rows.map Grid.ofRows
private theorem box30328_29_gram641_run32_eq : (box30328_29_gram641_run0.bind (run row30328Orientation.signs 11 0x65838573876387326532637087307630531063b882b6)) = box30328_29_gram641_run32 := by decide +kernel

private theorem box30328_29_gram641_run : box30328_29_gram640_left.bind (run row30328Orientation.signs 43 0x65838573876387326532637087307630531063b882b686736073b3a280a26572a372607263703270317063b8a8b782b6a2b572b5b3a571a5ba75b275a175867382738073875331726072b352b2715370327072507150) = box30328_29_gram641_run32 :=
  run_from_eq row30328Orientation.signs 32 11 0x65838573876387326532637087307630531063b882b686736073b3a280a26572a372607263703270317063b8a8b782b6a2b572b5b3a571a5ba75b275a175867382738073875331726072b352b2715370327072507150 box30328_29_gram641_run0_eq (box30328_29_gram641_run32_eq)

def box30328_29_gram641 : Tree 12 := .close 43 0x65838573876387326532637087307630531063b882b686736073b3a280a26572a372607263703270317063b8a8b782b6a2b572b5b3a571a5ba75b275a175867382738073875331726072b352b2715370327072507150
private theorem box30328_29_gram641_checked : box30328_29_gram641.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram640_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram641_run (by decide +kernel)

private def box30328_29_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram640_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a063b882b6b376b1a58673a15263b8a8b7b376a2b5a0b5876586738073b25163706520b1a571a56072a15263b865b7b3a7a2b572b5b0a5ba758673a85387535370))).map Grid.toRows)
private def box30328_29_gram642_run0 : Option (Grid 12) := box30328_29_gram642_run0Rows.map Grid.ofRows
private theorem box30328_29_gram642_run0_eq : (box30328_29_gram640_right.bind (run row30328Orientation.signs 32 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a063b882b6b376b1a58673a15263b8a8b7b376a2b5a0b5876586738073b25163706520b1a571a56072a15263b865b7b3a7a2b572b5b0a5ba758673a85387535370)) = box30328_29_gram642_run0 := by decide +kernel

private def box30328_29_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram642_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a0))).map Grid.toRows)
private def box30328_29_gram642_run32 : Option (Grid 12) := box30328_29_gram642_run32Rows.map Grid.ofRows
private theorem box30328_29_gram642_run32_eq : (box30328_29_gram642_run0.bind (run row30328Orientation.signs 32 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a0)) = box30328_29_gram642_run32 := by decide +kernel

private theorem box30328_29_gram642_run : box30328_29_gram640_right.bind (run row30328Orientation.signs 64 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a063b882b6b376b1a58673a15263b8a8b7b376a2b5a0b5876586738073b25163706520b1a571a56072a15263b865b7b3a7a2b572b5b0a5ba758673a85387535370) = box30328_29_gram642_run32 :=
  run_from_eq row30328Orientation.signs 32 32 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a063b882b6b376b1a58673a15263b8a8b7b376a2b5a0b5876586738073b25163706520b1a571a56072a15263b865b7b3a7a2b572b5b0a5ba758673a85387535370 box30328_29_gram642_run0_eq (box30328_29_gram642_run32_eq)

private def box30328_29_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram642_run32 0 0 0 5 (203704349958797) false).map Grid.toRows)
private def box30328_29_gram642_left : Option (Grid 12) := box30328_29_gram642_leftRows.map Grid.ofRows
private theorem box30328_29_gram642_left_eq : splitChild? row30328Orientation.signs box30328_29_gram642_run32 0 0 0 5 (203704349958797) false = box30328_29_gram642_left := by decide +kernel

private def box30328_29_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram642_run32 0 0 0 5 (203704349958797) true).map Grid.toRows)
private def box30328_29_gram642_right : Option (Grid 12) := box30328_29_gram642_rightRows.map Grid.ofRows
private theorem box30328_29_gram642_right_eq : splitChild? row30328Orientation.signs box30328_29_gram642_run32 0 0 0 5 (203704349958797) true = box30328_29_gram642_right := by decide +kernel

private def box30328_29_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram642_left.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251a05187b082a0637032707120721063b8a8b782b6b376a2b5a0b5b1a5b0a586738073a85380a2a3726072a152b052b2517251a05187b053703270715021508730))).map Grid.toRows)
private def box30328_29_gram643_run0 : Option (Grid 12) := box30328_29_gram643_run0Rows.map Grid.ofRows
private theorem box30328_29_gram643_run0_eq : (box30328_29_gram642_left.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251a05187b082a0637032707120721063b8a8b782b6b376a2b5a0b5b1a5b0a586738073a85380a2a3726072a152b052b2517251a05187b053703270715021508730)) = box30328_29_gram643_run0 := by decide +kernel

private def box30328_29_gram643_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram643_run0.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251))).map Grid.toRows)
private def box30328_29_gram643_run32 : Option (Grid 12) := box30328_29_gram643_run32Rows.map Grid.ofRows
private theorem box30328_29_gram643_run32_eq : (box30328_29_gram643_run0.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251)) = box30328_29_gram643_run32 := by decide +kernel

private def box30328_29_gram643_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram643_run32.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a2))).map Grid.toRows)
private def box30328_29_gram643_run64 : Option (Grid 12) := box30328_29_gram643_run64Rows.map Grid.ofRows
private theorem box30328_29_gram643_run64_eq : (box30328_29_gram643_run32.bind (run row30328Orientation.signs 32 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a2)) = box30328_29_gram643_run64 := by decide +kernel

private def box30328_29_gram643_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram643_run64.bind (run row30328Orientation.signs 7 0x632131606130312061a963b832a8))).map Grid.toRows)
private def box30328_29_gram643_run96 : Option (Grid 12) := box30328_29_gram643_run96Rows.map Grid.ofRows
private theorem box30328_29_gram643_run96_eq : (box30328_29_gram643_run64.bind (run row30328Orientation.signs 7 0x632131606130312061a963b832a8)) = box30328_29_gram643_run96 := by decide +kernel

private theorem box30328_29_gram643_run : box30328_29_gram642_left.bind (run row30328Orientation.signs 103 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251a05187b082a0637032707120721063b8a8b782b6b376a2b5a0b5b1a5b0a586738073a85380a2a3726072a152b052b2517251a05187b053703270715021508730) = box30328_29_gram643_run96 :=
  run_from_eq row30328Orientation.signs 32 71 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251a05187b082a0637032707120721063b8a8b782b6b376a2b5a0b5b1a5b0a586738073a85380a2a3726072a152b052b2517251a05187b053703270715021508730 box30328_29_gram643_run0_eq (run_from_eq row30328Orientation.signs 32 39 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251 box30328_29_gram643_run32_eq (run_from_eq row30328Orientation.signs 32 7 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a2 box30328_29_gram643_run64_eq (box30328_29_gram643_run96_eq)))

def box30328_29_gram643 : Tree 12 := .close 103 0x632131606130312061a963b832a8a8b7a6b7a3b7b38782b6a2b5b3a5768586758765918498728172a152815287326532b25182a05310321063b8a8b782b6a2b5a0b5b1a5876586738073a85397a280a2a152b052a832b251a05187b082a06370317087306520b310531063b882b692a6b376a2b5b1a5b0a58673807380a2a6726572a37231726072a152b052b251a05187b082a0637032707120721063b8a8b782b6b376a2b5a0b5b1a5b0a586738073a85380a2a3726072a152b052b2517251a05187b053703270715021508730
private theorem box30328_29_gram643_checked : box30328_29_gram643.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram642_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram643_run (by decide +kernel)

private def box30328_29_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram642_right.bind (run row30328Orientation.signs 32 0x70868765768386738073875380a2a832653287305310321063b880a2a37282a0637031703120a8b782b6a2b5b3a5a07586738073a85387536072b251537032707250715021508730))).map Grid.toRows)
private def box30328_29_gram644_run0 : Option (Grid 12) := box30328_29_gram644_run0Rows.map Grid.ofRows
private theorem box30328_29_gram644_run0_eq : (box30328_29_gram642_right.bind (run row30328Orientation.signs 32 0x70868765768386738073875380a2a832653287305310321063b880a2a37282a0637031703120a8b782b6a2b5b3a5a07586738073a85387536072b251537032707250715021508730)) = box30328_29_gram644_run0 := by decide +kernel

private def box30328_29_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram644_run0.bind (run row30328Orientation.signs 4 0x7086876576838673))).map Grid.toRows)
private def box30328_29_gram644_run32 : Option (Grid 12) := box30328_29_gram644_run32Rows.map Grid.ofRows
private theorem box30328_29_gram644_run32_eq : (box30328_29_gram644_run0.bind (run row30328Orientation.signs 4 0x7086876576838673)) = box30328_29_gram644_run32 := by decide +kernel

private theorem box30328_29_gram644_run : box30328_29_gram642_right.bind (run row30328Orientation.signs 36 0x70868765768386738073875380a2a832653287305310321063b880a2a37282a0637031703120a8b782b6a2b5b3a5a07586738073a85387536072b251537032707250715021508730) = box30328_29_gram644_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x70868765768386738073875380a2a832653287305310321063b880a2a37282a0637031703120a8b782b6a2b5b3a5a07586738073a85387536072b251537032707250715021508730 box30328_29_gram644_run0_eq (box30328_29_gram644_run32_eq)

def box30328_29_gram644 : Tree 12 := .close 36 0x70868765768386738073875380a2a832653287305310321063b880a2a37282a0637031703120a8b782b6a2b5b3a5a07586738073a85387536072b251537032707250715021508730
private theorem box30328_29_gram644_checked : box30328_29_gram644.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram642_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram644_run (by decide +kernel)

def box30328_29_gram642 : Tree 12 := .split 64 0x63b8a8b7b1a580a2a15282a08730a8b782b6b376a2b5a0b5867380a2b25182a0873063b8b376b1a58673807380a2a15263b882b6b376a2b58673b052b25182a063b882b6b376b1a58673a15263b8a8b7b376a2b5a0b5876586738073b25163706520b1a571a56072a15263b865b7b3a7a2b572b5b0a5ba758673a85387535370 0 5 (203704349958797) box30328_29_gram643 box30328_29_gram644
private theorem box30328_29_gram642_checked : box30328_29_gram642.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram640_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram642_run box30328_29_gram642_left_eq box30328_29_gram642_right_eq box30328_29_gram643_checked box30328_29_gram644_checked

def box30328_29_gram640 : Tree 12 := .split 40 0x63b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b376867363b8b37686736370b3a5b1a571a587536072a1b0a37053707250 5 7 (-139431499210143) box30328_29_gram641 box30328_29_gram642
private theorem box30328_29_gram640_checked : box30328_29_gram640.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram639_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram640_run box30328_29_gram640_left_eq box30328_29_gram640_right_eq box30328_29_gram641_checked box30328_29_gram642_checked

private def box30328_29_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram639_right.bind (run row30328Orientation.signs 32 0x76808750873080736073875380a2a83282a0531063b882b6867363703170312063b8a8b7a2b5a0b5b3a571a5b275a175b0758673a0738073a8538753a3726072b352b27163705370327072507150))).map Grid.toRows)
private def box30328_29_gram645_run0 : Option (Grid 12) := box30328_29_gram645_run0Rows.map Grid.ofRows
private theorem box30328_29_gram645_run0_eq : (box30328_29_gram639_right.bind (run row30328Orientation.signs 32 0x76808750873080736073875380a2a83282a0531063b882b6867363703170312063b8a8b7a2b5a0b5b3a571a5b275a175b0758673a0738073a8538753a3726072b352b27163705370327072507150)) = box30328_29_gram645_run0 := by decide +kernel

private def box30328_29_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram645_run0.bind (run row30328Orientation.signs 7 0x76808750873080736073875380a2))).map Grid.toRows)
private def box30328_29_gram645_run32 : Option (Grid 12) := box30328_29_gram645_run32Rows.map Grid.ofRows
private theorem box30328_29_gram645_run32_eq : (box30328_29_gram645_run0.bind (run row30328Orientation.signs 7 0x76808750873080736073875380a2)) = box30328_29_gram645_run32 := by decide +kernel

private theorem box30328_29_gram645_run : box30328_29_gram639_right.bind (run row30328Orientation.signs 39 0x76808750873080736073875380a2a83282a0531063b882b6867363703170312063b8a8b7a2b5a0b5b3a571a5b275a175b0758673a0738073a8538753a3726072b352b27163705370327072507150) = box30328_29_gram645_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x76808750873080736073875380a2a83282a0531063b882b6867363703170312063b8a8b7a2b5a0b5b3a571a5b275a175b0758673a0738073a8538753a3726072b352b27163705370327072507150 box30328_29_gram645_run0_eq (box30328_29_gram645_run32_eq)

def box30328_29_gram645 : Tree 12 := .close 39 0x76808750873080736073875380a2a83282a0531063b882b6867363703170312063b8a8b7a2b5a0b5b3a571a5b275a175b0758673a0738073a8538753a3726072b352b27163705370327072507150
private theorem box30328_29_gram645_checked : box30328_29_gram645.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram639_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram645_run (by decide +kernel)

def box30328_29_gram639 : Tree 12 := .split 20 0xb1a5a1b071a563726072b052a1b0b2a03270a2b572b5a0b5b052b2a0a0b5b0a5b0a7a0b572502150 0 7 (85577842500922) box30328_29_gram640 box30328_29_gram645
theorem box30328_29_gram639_checked : box30328_29_gram639.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram629_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram639_run box30328_29_gram639_left_eq box30328_29_gram639_right_eq box30328_29_gram640_checked box30328_29_gram645_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
