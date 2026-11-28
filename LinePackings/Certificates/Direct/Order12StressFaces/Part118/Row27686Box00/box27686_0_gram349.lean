module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram321_right.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_0_gram349_run0 : Option (Grid 12) := box27686_0_gram349_run0Rows.map Grid.ofRows
private theorem box27686_0_gram349_run0_eq : (box27686_0_gram321_right.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_0_gram349_run0 := by decide +kernel

private theorem box27686_0_gram349_run : box27686_0_gram321_right.bind (run row27686Orientation.signs 2 0x32707031) = box27686_0_gram349_run0 :=
  box27686_0_gram349_run0_eq

private def box27686_0_gram349_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram349_run0 0 0 1 10 (61200558828427) false).map Grid.toRows)
private def box27686_0_gram349_left : Option (Grid 12) := box27686_0_gram349_leftRows.map Grid.ofRows
private theorem box27686_0_gram349_left_eq : splitChild? row27686Orientation.signs box27686_0_gram349_run0 0 0 1 10 (61200558828427) false = box27686_0_gram349_left := by decide +kernel

private def box27686_0_gram349_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram349_run0 0 0 1 10 (61200558828427) true).map Grid.toRows)
private def box27686_0_gram349_right : Option (Grid 12) := box27686_0_gram349_rightRows.map Grid.ofRows
private theorem box27686_0_gram349_right_eq : splitChild? row27686Orientation.signs box27686_0_gram349_run0 0 0 1 10 (61200558828427) true = box27686_0_gram349_right := by decide +kernel

private def box27686_0_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram349_left.bind (run row27686Orientation.signs 16 0x21303210217321303210217321303210217321303210217387a1213032102173))).map Grid.toRows)
private def box27686_0_gram350_run0 : Option (Grid 12) := box27686_0_gram350_run0Rows.map Grid.ofRows
private theorem box27686_0_gram350_run0_eq : (box27686_0_gram349_left.bind (run row27686Orientation.signs 16 0x21303210217321303210217321303210217321303210217387a1213032102173)) = box27686_0_gram350_run0 := by decide +kernel

private theorem box27686_0_gram350_run : box27686_0_gram349_left.bind (run row27686Orientation.signs 16 0x21303210217321303210217321303210217321303210217387a1213032102173) = box27686_0_gram350_run0 :=
  box27686_0_gram350_run0_eq

private def box27686_0_gram350_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram350_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
private def box27686_0_gram350_left : Option (Grid 12) := box27686_0_gram350_leftRows.map Grid.ofRows
private theorem box27686_0_gram350_left_eq : splitChild? row27686Orientation.signs box27686_0_gram350_run0 0 0 3 7 (33778390474814) false = box27686_0_gram350_left := by decide +kernel

private def box27686_0_gram350_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram350_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
private def box27686_0_gram350_right : Option (Grid 12) := box27686_0_gram350_rightRows.map Grid.ofRows
private theorem box27686_0_gram350_right_eq : splitChild? row27686Orientation.signs box27686_0_gram350_run0 0 0 3 7 (33778390474814) true = box27686_0_gram350_right := by decide +kernel

private def box27686_0_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram350_left.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a9839783827381732173807376537132703287a175a191802130981032109174978381732173807363727132703287a1983021303210a38781732173807370327031))).map Grid.toRows)
private def box27686_0_gram351_run0 : Option (Grid 12) := box27686_0_gram351_run0Rows.map Grid.ofRows
private theorem box27686_0_gram351_run0_eq : (box27686_0_gram350_left.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a9839783827381732173807376537132703287a175a191802130981032109174978381732173807363727132703287a1983021303210a38781732173807370327031)) = box27686_0_gram351_run0 := by decide +kernel

private def box27686_0_gram351_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram351_run0.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a983))).map Grid.toRows)
private def box27686_0_gram351_run32 : Option (Grid 12) := box27686_0_gram351_run32Rows.map Grid.ofRows
private theorem box27686_0_gram351_run32_eq : (box27686_0_gram351_run0.bind (run row27686Orientation.signs 32 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a983)) = box27686_0_gram351_run32 := by decide +kernel

private def box27686_0_gram351_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram351_run32.bind (run row27686Orientation.signs 9 0xb273b763b792b38263727632927182719731))).map Grid.toRows)
private def box27686_0_gram351_run64 : Option (Grid 12) := box27686_0_gram351_run64Rows.map Grid.ofRows
private theorem box27686_0_gram351_run64_eq : (box27686_0_gram351_run32.bind (run row27686Orientation.signs 9 0xb273b763b792b38263727632927182719731)) = box27686_0_gram351_run64 := by decide +kernel

private theorem box27686_0_gram351_run : box27686_0_gram350_left.bind (run row27686Orientation.signs 73 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a9839783827381732173807376537132703287a175a191802130981032109174978381732173807363727132703287a1983021303210a38781732173807370327031) = box27686_0_gram351_run64 :=
  run_from_eq row27686Orientation.signs 32 41 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a9839783827381732173807376537132703287a175a191802130981032109174978381732173807363727132703287a1983021303210a38781732173807370327031 box27686_0_gram351_run0_eq (run_from_eq row27686Orientation.signs 32 9 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a983 box27686_0_gram351_run32_eq (box27686_0_gram351_run64_eq))

def box27686_0_gram351 : Tree 12 := .close 73 0xb273b763b792b382637276329271827197317321b790b29082302130321063b8b398b098719491749783b0838173217380738672713287a192a18091a981a27197419031918021309810321071949174a9839783827381732173807376537132703287a175a191802130981032109174978381732173807363727132703287a1983021303210a38781732173807370327031
private theorem box27686_0_gram351_checked : box27686_0_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram350_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram351_run (by decide +kernel)

private def box27686_0_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram350_right.bind (run row27686Orientation.signs 4 0x8471983081738073))).map Grid.toRows)
private def box27686_0_gram352_run0 : Option (Grid 12) := box27686_0_gram352_run0Rows.map Grid.ofRows
private theorem box27686_0_gram352_run0_eq : (box27686_0_gram350_right.bind (run row27686Orientation.signs 4 0x8471983081738073)) = box27686_0_gram352_run0 := by decide +kernel

private theorem box27686_0_gram352_run : box27686_0_gram350_right.bind (run row27686Orientation.signs 4 0x8471983081738073) = box27686_0_gram352_run0 :=
  box27686_0_gram352_run0_eq

private def box27686_0_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram352_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram352_left : Option (Grid 12) := box27686_0_gram352_leftRows.map Grid.ofRows
private theorem box27686_0_gram352_left_eq : splitChild? row27686Orientation.signs box27686_0_gram352_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram352_left := by decide +kernel

private def box27686_0_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram352_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram352_right : Option (Grid 12) := box27686_0_gram352_rightRows.map Grid.ofRows
private theorem box27686_0_gram352_right_eq : splitChild? row27686Orientation.signs box27686_0_gram352_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram352_right := by decide +kernel

private def box27686_0_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram352_left.bind (run row27686Orientation.signs 13 0x81a77184817487418490981084a791749783807387a1a4717031))).map Grid.toRows)
private def box27686_0_gram353_run0 : Option (Grid 12) := box27686_0_gram353_run0Rows.map Grid.ofRows
private theorem box27686_0_gram353_run0_eq : (box27686_0_gram352_left.bind (run row27686Orientation.signs 13 0x81a77184817487418490981084a791749783807387a1a4717031)) = box27686_0_gram353_run0 := by decide +kernel

private theorem box27686_0_gram353_run : box27686_0_gram352_left.bind (run row27686Orientation.signs 13 0x81a77184817487418490981084a791749783807387a1a4717031) = box27686_0_gram353_run0 :=
  box27686_0_gram353_run0_eq

def box27686_0_gram353 : Tree 12 := .close 13 0x81a77184817487418490981084a791749783807387a1a4717031
private theorem box27686_0_gram353_checked : box27686_0_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram352_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram353_run (by decide +kernel)

private def box27686_0_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram352_right.bind (run row27686Orientation.signs 22 0x612063726072765363722130321076536372703221303210213032102173213032108173217387a175a17031))).map Grid.toRows)
private def box27686_0_gram354_run0 : Option (Grid 12) := box27686_0_gram354_run0Rows.map Grid.ofRows
private theorem box27686_0_gram354_run0_eq : (box27686_0_gram352_right.bind (run row27686Orientation.signs 22 0x612063726072765363722130321076536372703221303210213032102173213032108173217387a175a17031)) = box27686_0_gram354_run0 := by decide +kernel

private theorem box27686_0_gram354_run : box27686_0_gram352_right.bind (run row27686Orientation.signs 22 0x612063726072765363722130321076536372703221303210213032102173213032108173217387a175a17031) = box27686_0_gram354_run0 :=
  box27686_0_gram354_run0_eq

private def box27686_0_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram354_run0 0 0 1 10 (37405218451168) false).map Grid.toRows)
private def box27686_0_gram354_left : Option (Grid 12) := box27686_0_gram354_leftRows.map Grid.ofRows
private theorem box27686_0_gram354_left_eq : splitChild? row27686Orientation.signs box27686_0_gram354_run0 0 0 1 10 (37405218451168) false = box27686_0_gram354_left := by decide +kernel

private def box27686_0_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram354_run0 0 0 1 10 (37405218451168) true).map Grid.toRows)
private def box27686_0_gram354_right : Option (Grid 12) := box27686_0_gram354_rightRows.map Grid.ofRows
private theorem box27686_0_gram354_right_eq : splitChild? row27686Orientation.signs box27686_0_gram354_run0 0 0 1 10 (37405218451168) true = box27686_0_gram354_right := by decide +kernel

private def box27686_0_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram354_left.bind (run row27686Orientation.signs 32 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287218782b6528698749574a9839783b283b0838673857352736372763284a154a1a48140816371849091809840b3a884a7618782738073765387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram355_run0 : Option (Grid 12) := box27686_0_gram355_run0Rows.map Grid.ofRows
private theorem box27686_0_gram355_run0_eq : (box27686_0_gram354_left.bind (run row27686Orientation.signs 32 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287218782b6528698749574a9839783b283b0838673857352736372763284a154a1a48140816371849091809840b3a884a7618782738073765387a175a1a471a371)) = box27686_0_gram355_run0 := by decide +kernel

private def box27686_0_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram355_run0.bind (run row27686Orientation.signs 32 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287))).map Grid.toRows)
private def box27686_0_gram355_run32 : Option (Grid 12) := box27686_0_gram355_run32Rows.map Grid.ofRows
private theorem box27686_0_gram355_run32_eq : (box27686_0_gram355_run0.bind (run row27686Orientation.signs 32 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287)) = box27686_0_gram355_run32 := by decide +kernel

private def box27686_0_gram355_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram355_run32.bind (run row27686Orientation.signs 8 0xb065b094b574b593b493b78354735073))).map Grid.toRows)
private def box27686_0_gram355_run64 : Option (Grid 12) := box27686_0_gram355_run64Rows.map Grid.ofRows
private theorem box27686_0_gram355_run64_eq : (box27686_0_gram355_run32.bind (run row27686Orientation.signs 8 0xb065b094b574b593b493b78354735073)) = box27686_0_gram355_run64 := by decide +kernel

private theorem box27686_0_gram355_run : box27686_0_gram354_left.bind (run row27686Orientation.signs 72 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287218782b6528698749574a9839783b283b0838673857352736372763284a154a1a48140816371849091809840b3a884a7618782738073765387a175a1a471a371) = box27686_0_gram355_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287218782b6528698749574a9839783b283b0838673857352736372763284a154a1a48140816371849091809840b3a884a7618782738073765387a175a1a471a371 box27686_0_gram355_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287 box27686_0_gram355_run32_eq (box27686_0_gram355_run64_eq))

def box27686_0_gram355 : Tree 12 := .close 72 0xb065b094b574b593b493b78354735073956375639653504343a2b482a38273826382847263726072b762b362763295a1a28170814081a2718271425153214321802184902130321096b8638743874287218782b6528698749574a9839783b283b0838673857352736372763284a154a1a48140816371849091809840b3a884a7618782738073765387a175a1a471a371
private theorem box27686_0_gram355_checked : box27686_0_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram354_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram355_run (by decide +kernel)

private def box27686_0_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram354_right.bind (run row27686Orientation.signs 25 0xa261a651a621618761756152763263a886a5a685857352738672635285a185715371a6218273527387a175a152a1a371a271))).map Grid.toRows)
private def box27686_0_gram356_run0 : Option (Grid 12) := box27686_0_gram356_run0Rows.map Grid.ofRows
private theorem box27686_0_gram356_run0_eq : (box27686_0_gram354_right.bind (run row27686Orientation.signs 25 0xa261a651a621618761756152763263a886a5a685857352738672635285a185715371a6218273527387a175a152a1a371a271)) = box27686_0_gram356_run0 := by decide +kernel

private theorem box27686_0_gram356_run : box27686_0_gram354_right.bind (run row27686Orientation.signs 25 0xa261a651a621618761756152763263a886a5a685857352738672635285a185715371a6218273527387a175a152a1a371a271) = box27686_0_gram356_run0 :=
  box27686_0_gram356_run0_eq

def box27686_0_gram356 : Tree 12 := .close 25 0xa261a651a621618761756152763263a886a5a685857352738672635285a185715371a6218273527387a175a152a1a371a271
private theorem box27686_0_gram356_checked : box27686_0_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram354_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram356_run (by decide +kernel)

def box27686_0_gram354 : Tree 12 := .split 22 0x612063726072765363722130321076536372703221303210213032102173213032108173217387a175a17031 1 10 (37405218451168) box27686_0_gram355 box27686_0_gram356
private theorem box27686_0_gram354_checked : box27686_0_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram354_run box27686_0_gram354_left_eq box27686_0_gram354_right_eq box27686_0_gram355_checked box27686_0_gram356_checked

def box27686_0_gram352 : Tree 12 := .split 4 0x8471983081738073 1 7 (-37405218451169) box27686_0_gram353 box27686_0_gram354
private theorem box27686_0_gram352_checked : box27686_0_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram350_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram352_run box27686_0_gram352_left_eq box27686_0_gram352_right_eq box27686_0_gram353_checked box27686_0_gram354_checked

def box27686_0_gram350 : Tree 12 := .split 16 0x21303210217321303210217321303210217321303210217387a1213032102173 3 7 (33778390474814) box27686_0_gram351 box27686_0_gram352
private theorem box27686_0_gram350_checked : box27686_0_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram349_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram350_run box27686_0_gram350_left_eq box27686_0_gram350_right_eq box27686_0_gram351_checked box27686_0_gram352_checked

private def box27686_0_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371))).map Grid.toRows)
private def box27686_0_gram357_run0 : Option (Grid 12) := box27686_0_gram357_run0Rows.map Grid.ofRows
private theorem box27686_0_gram357_run0_eq : (box27686_0_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371)) = box27686_0_gram357_run0 := by decide +kernel

private theorem box27686_0_gram357_run : box27686_0_gram349_right.bind (run row27686Orientation.signs 2 0xa273a371) = box27686_0_gram357_run0 :=
  box27686_0_gram357_run0_eq

private def box27686_0_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram357_run0 0 0 3 7 (33778390474814) false).map Grid.toRows)
private def box27686_0_gram357_left : Option (Grid 12) := box27686_0_gram357_leftRows.map Grid.ofRows
private theorem box27686_0_gram357_left_eq : splitChild? row27686Orientation.signs box27686_0_gram357_run0 0 0 3 7 (33778390474814) false = box27686_0_gram357_left := by decide +kernel

private def box27686_0_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram357_run0 0 0 3 7 (33778390474814) true).map Grid.toRows)
private def box27686_0_gram357_right : Option (Grid 12) := box27686_0_gram357_rightRows.map Grid.ofRows
private theorem box27686_0_gram357_right_eq : splitChild? row27686Orientation.signs box27686_0_gram357_run0 0 0 3 7 (33778390474814) true = box27686_0_gram357_right := by decide +kernel

private def box27686_0_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram357_left.bind (run row27686Orientation.signs 19 0x7132847121303210217321303210217371327032213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_0_gram358_run0 : Option (Grid 12) := box27686_0_gram358_run0Rows.map Grid.ofRows
private theorem box27686_0_gram358_run0_eq : (box27686_0_gram357_left.bind (run row27686Orientation.signs 19 0x7132847121303210217321303210217371327032213032102173213032102173213032102173)) = box27686_0_gram358_run0 := by decide +kernel

private theorem box27686_0_gram358_run : box27686_0_gram357_left.bind (run row27686Orientation.signs 19 0x7132847121303210217321303210217371327032213032102173213032102173213032102173) = box27686_0_gram358_run0 :=
  box27686_0_gram358_run0_eq

private def box27686_0_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram358_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram358_left : Option (Grid 12) := box27686_0_gram358_leftRows.map Grid.ofRows
private theorem box27686_0_gram358_left_eq : splitChild? row27686Orientation.signs box27686_0_gram358_run0 0 0 1 10 (84995899205686) false = box27686_0_gram358_left := by decide +kernel

private def box27686_0_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram358_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram358_right : Option (Grid 12) := box27686_0_gram358_rightRows.map Grid.ofRows
private theorem box27686_0_gram358_right_eq : splitChild? row27686Orientation.signs box27686_0_gram358_run0 0 0 1 10 (84995899205686) true = box27686_0_gram358_right := by decide +kernel

private def box27686_0_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram358_left.bind (run row27686Orientation.signs 32 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a9719731a621862184909180981091749783827381738073615287a198109174978352738173807387a185715371984084a781738073637287a175a1a471a2717031))).map Grid.toRows)
private def box27686_0_gram359_run0 : Option (Grid 12) := box27686_0_gram359_run0Rows.map Grid.ofRows
private theorem box27686_0_gram359_run0_eq : (box27686_0_gram358_left.bind (run row27686Orientation.signs 32 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a9719731a621862184909180981091749783827381738073615287a198109174978352738173807387a185715371984084a781738073637287a175a1a471a2717031)) = box27686_0_gram359_run0 := by decide +kernel

private def box27686_0_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram359_run0.bind (run row27686Orientation.signs 20 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a971))).map Grid.toRows)
private def box27686_0_gram359_run32 : Option (Grid 12) := box27686_0_gram359_run32Rows.map Grid.ofRows
private theorem box27686_0_gram359_run32_eq : (box27686_0_gram359_run0.bind (run row27686Orientation.signs 20 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a971)) = box27686_0_gram359_run32 := by decide +kernel

private theorem box27686_0_gram359_run : box27686_0_gram358_left.bind (run row27686Orientation.signs 52 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a9719731a621862184909180981091749783827381738073615287a198109174978352738173807387a185715371984084a781738073637287a175a1a471a2717031) = box27686_0_gram359_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a9719731a621862184909180981091749783827381738073615287a198109174978352738173807387a185715371984084a781738073637287a175a1a471a2717031 box27686_0_gram359_run0_eq (box27686_0_gram359_run32_eq)

def box27686_0_gram359 : Tree 12 := .close 52 0x763276917651973163b961a996b8b39861a5a6857184a9749174978387a185a184a1a981a481a9719731a621862184909180981091749783827381738073615287a198109174978352738173807387a185715371984084a781738073637287a175a1a471a2717031
private theorem box27686_0_gram359_checked : box27686_0_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram359_run (by decide +kernel)

private def box27686_0_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram358_right.bind (run row27686Orientation.signs 32 0x61a26182a6818261862121303210218661a5a27382738173a382873287a186718261a6218621762161a5817376a287a1a62161a5817387a1a62161a58173a653635287a15371a273827352738173637287a175a1a3713210))).map Grid.toRows)
private def box27686_0_gram360_run0 : Option (Grid 12) := box27686_0_gram360_run0Rows.map Grid.ofRows
private theorem box27686_0_gram360_run0_eq : (box27686_0_gram358_right.bind (run row27686Orientation.signs 32 0x61a26182a6818261862121303210218661a5a27382738173a382873287a186718261a6218621762161a5817376a287a1a62161a5817387a1a62161a58173a653635287a15371a273827352738173637287a175a1a3713210)) = box27686_0_gram360_run0 := by decide +kernel

private def box27686_0_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram360_run0.bind (run row27686Orientation.signs 12 0x61a26182a6818261862121303210218661a5a27382738173))).map Grid.toRows)
private def box27686_0_gram360_run32 : Option (Grid 12) := box27686_0_gram360_run32Rows.map Grid.ofRows
private theorem box27686_0_gram360_run32_eq : (box27686_0_gram360_run0.bind (run row27686Orientation.signs 12 0x61a26182a6818261862121303210218661a5a27382738173)) = box27686_0_gram360_run32 := by decide +kernel

private theorem box27686_0_gram360_run : box27686_0_gram358_right.bind (run row27686Orientation.signs 44 0x61a26182a6818261862121303210218661a5a27382738173a382873287a186718261a6218621762161a5817376a287a1a62161a5817387a1a62161a58173a653635287a15371a273827352738173637287a175a1a3713210) = box27686_0_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x61a26182a6818261862121303210218661a5a27382738173a382873287a186718261a6218621762161a5817376a287a1a62161a5817387a1a62161a58173a653635287a15371a273827352738173637287a175a1a3713210 box27686_0_gram360_run0_eq (box27686_0_gram360_run32_eq)

def box27686_0_gram360 : Tree 12 := .close 44 0x61a26182a6818261862121303210218661a5a27382738173a382873287a186718261a6218621762161a5817376a287a1a62161a5817387a1a62161a58173a653635287a15371a273827352738173637287a175a1a3713210
private theorem box27686_0_gram360_checked : box27686_0_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram360_run (by decide +kernel)

def box27686_0_gram358 : Tree 12 := .split 19 0x7132847121303210217321303210217371327032213032102173213032102173213032102173 1 10 (84995899205686) box27686_0_gram359 box27686_0_gram360
private theorem box27686_0_gram358_checked : box27686_0_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram357_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram358_run box27686_0_gram358_left_eq box27686_0_gram358_right_eq box27686_0_gram359_checked box27686_0_gram360_checked

private def box27686_0_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram357_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173213032102173))).map Grid.toRows)
private def box27686_0_gram361_run0 : Option (Grid 12) := box27686_0_gram361_run0Rows.map Grid.ofRows
private theorem box27686_0_gram361_run0_eq : (box27686_0_gram357_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173213032102173)) = box27686_0_gram361_run0 := by decide +kernel

private theorem box27686_0_gram361_run : box27686_0_gram357_right.bind (run row27686Orientation.signs 13 0x2173213032102173213032102173213032102173213032102173) = box27686_0_gram361_run0 :=
  box27686_0_gram361_run0_eq

private def box27686_0_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram361_run0 0 0 1 7 (-37405218451169) false).map Grid.toRows)
private def box27686_0_gram361_left : Option (Grid 12) := box27686_0_gram361_leftRows.map Grid.ofRows
private theorem box27686_0_gram361_left_eq : splitChild? row27686Orientation.signs box27686_0_gram361_run0 0 0 1 7 (-37405218451169) false = box27686_0_gram361_left := by decide +kernel

private def box27686_0_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram361_run0 0 0 1 7 (-37405218451169) true).map Grid.toRows)
private def box27686_0_gram361_right : Option (Grid 12) := box27686_0_gram361_rightRows.map Grid.ofRows
private theorem box27686_0_gram361_right_eq : splitChild? row27686Orientation.signs box27686_0_gram361_run0 0 0 1 7 (-37405218451169) true = box27686_0_gram361_right := by decide +kernel

private def box27686_0_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram361_left.bind (run row27686Orientation.signs 4 0x8471703121303210))).map Grid.toRows)
private def box27686_0_gram362_run0 : Option (Grid 12) := box27686_0_gram362_run0Rows.map Grid.ofRows
private theorem box27686_0_gram362_run0_eq : (box27686_0_gram361_left.bind (run row27686Orientation.signs 4 0x8471703121303210)) = box27686_0_gram362_run0 := by decide +kernel

private theorem box27686_0_gram362_run : box27686_0_gram361_left.bind (run row27686Orientation.signs 4 0x8471703121303210) = box27686_0_gram362_run0 :=
  box27686_0_gram362_run0_eq

private def box27686_0_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram362_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram362_left : Option (Grid 12) := box27686_0_gram362_leftRows.map Grid.ofRows
private theorem box27686_0_gram362_left_eq : splitChild? row27686Orientation.signs box27686_0_gram362_run0 0 0 1 10 (84995899205686) false = box27686_0_gram362_left := by decide +kernel

private def box27686_0_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram362_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram362_right : Option (Grid 12) := box27686_0_gram362_rightRows.map Grid.ofRows
private theorem box27686_0_gram362_right_eq : splitChild? row27686Orientation.signs box27686_0_gram362_run0 0 0 1 10 (84995899205686) true = box27686_0_gram362_right := by decide +kernel

private def box27686_0_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram362_left.bind (run row27686Orientation.signs 28 0x9174917373919781987197317194917481939783917387a197819871973181909180981091749783807387a1984084a78173807387a1a471))).map Grid.toRows)
private def box27686_0_gram363_run0 : Option (Grid 12) := box27686_0_gram363_run0Rows.map Grid.ofRows
private theorem box27686_0_gram363_run0_eq : (box27686_0_gram362_left.bind (run row27686Orientation.signs 28 0x9174917373919781987197317194917481939783917387a197819871973181909180981091749783807387a1984084a78173807387a1a471)) = box27686_0_gram363_run0 := by decide +kernel

private theorem box27686_0_gram363_run : box27686_0_gram362_left.bind (run row27686Orientation.signs 28 0x9174917373919781987197317194917481939783917387a197819871973181909180981091749783807387a1984084a78173807387a1a471) = box27686_0_gram363_run0 :=
  box27686_0_gram363_run0_eq

def box27686_0_gram363 : Tree 12 := .close 28 0x9174917373919781987197317194917481939783917387a197819871973181909180981091749783807387a1984084a78173807387a1a471
private theorem box27686_0_gram363_checked : box27686_0_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram363_run (by decide +kernel)

private def box27686_0_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram362_right.bind (run row27686Orientation.signs 31 0x917387a191749783817387a19871973191749783817387a1817387a140319840849384738173807387a14371984084a743a78173807387a175a1a471a371))).map Grid.toRows)
private def box27686_0_gram364_run0 : Option (Grid 12) := box27686_0_gram364_run0Rows.map Grid.ofRows
private theorem box27686_0_gram364_run0_eq : (box27686_0_gram362_right.bind (run row27686Orientation.signs 31 0x917387a191749783817387a19871973191749783817387a1817387a140319840849384738173807387a14371984084a743a78173807387a175a1a471a371)) = box27686_0_gram364_run0 := by decide +kernel

private theorem box27686_0_gram364_run : box27686_0_gram362_right.bind (run row27686Orientation.signs 31 0x917387a191749783817387a19871973191749783817387a1817387a140319840849384738173807387a14371984084a743a78173807387a175a1a471a371) = box27686_0_gram364_run0 :=
  box27686_0_gram364_run0_eq

private def box27686_0_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram364_run0 0 0 3 7 (45935119804611) false).map Grid.toRows)
private def box27686_0_gram364_left : Option (Grid 12) := box27686_0_gram364_leftRows.map Grid.ofRows
private theorem box27686_0_gram364_left_eq : splitChild? row27686Orientation.signs box27686_0_gram364_run0 0 0 3 7 (45935119804611) false = box27686_0_gram364_left := by decide +kernel

private def box27686_0_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram364_run0 0 0 3 7 (45935119804611) true).map Grid.toRows)
private def box27686_0_gram364_right : Option (Grid 12) := box27686_0_gram364_rightRows.map Grid.ofRows
private theorem box27686_0_gram364_right_eq : splitChild? row27686Orientation.signs box27686_0_gram364_run0 0 0 3 7 (45935119804611) true = box27686_0_gram364_right := by decide +kernel

private def box27686_0_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram364_left.bind (run row27686Orientation.signs 32 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173a0738073a6536352703287a184a1809187419731903140318490213063209810321091749783847352739173817321738073607270328091a371537143717031))).map Grid.toRows)
private def box27686_0_gram365_run0 : Option (Grid 12) := box27686_0_gram365_run0Rows.map Grid.ofRows
private theorem box27686_0_gram365_run0_eq : (box27686_0_gram364_left.bind (run row27686Orientation.signs 32 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173a0738073a6536352703287a184a1809187419731903140318490213063209810321091749783847352739173817321738073607270328091a371537143717031)) = box27686_0_gram365_run0 := by decide +kernel

private def box27686_0_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram365_run0.bind (run row27686Orientation.signs 32 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173))).map Grid.toRows)
private def box27686_0_gram365_run32 : Option (Grid 12) := box27686_0_gram365_run32Rows.map Grid.ofRows
private theorem box27686_0_gram365_run32_eq : (box27686_0_gram365_run0.bind (run row27686Orientation.signs 32 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173)) = box27686_0_gram365_run32 := by decide +kernel

private def box27686_0_gram365_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram365_run32.bind (run row27686Orientation.signs 10 0x643164909610641063b961a960a996b8b39861a5))).map Grid.toRows)
private def box27686_0_gram365_run64 : Option (Grid 12) := box27686_0_gram365_run64Rows.map Grid.ofRows
private theorem box27686_0_gram365_run64_eq : (box27686_0_gram365_run32.bind (run row27686Orientation.signs 10 0x643164909610641063b961a960a996b8b39861a5)) = box27686_0_gram365_run64 := by decide +kernel

private theorem box27686_0_gram365_run : box27686_0_gram364_left.bind (run row27686Orientation.signs 74 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173a0738073a6536352703287a184a1809187419731903140318490213063209810321091749783847352739173817321738073607270328091a371537143717031) = box27686_0_gram365_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173a0738073a6536352703287a184a1809187419731903140318490213063209810321091749783847352739173817321738073607270328091a371537143717031 box27686_0_gram365_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173 box27686_0_gram365_run32_eq (box27686_0_gram365_run64_eq))

def box27686_0_gram365 : Tree 12 := .close 74 0x643164909610641063b961a960a996b8b39861a5a685a974978385736472607287a196a1a981a481a081a9718741973142319031a62186218490823021309810321061a5709491749783a2738273917381732173a0738073a6536352703287a184a1809187419731903140318490213063209810321091749783847352739173817321738073607270328091a371537143717031
private theorem box27686_0_gram365_checked : box27686_0_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram365_run (by decide +kernel)

private def box27686_0_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram364_right.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193819397839873a2739173807387a184718741973190318490b398917484938193978387a18091403198109174819397839173807380919871a371437197317031))).map Grid.toRows)
private def box27686_0_gram366_run0 : Option (Grid 12) := box27686_0_gram366_run0Rows.map Grid.ofRows
private theorem box27686_0_gram366_run0_eq : (box27686_0_gram364_right.bind (run row27686Orientation.signs 32 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193819397839873a2739173807387a184718741973190318490b398917484938193978387a18091403198109174819397839173807380919871a371437197317031)) = box27686_0_gram366_run0 := by decide +kernel

private def box27686_0_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram366_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193))).map Grid.toRows)
private def box27686_0_gram366_run32 : Option (Grid 12) := box27686_0_gram366_run32Rows.map Grid.ofRows
private theorem box27686_0_gram366_run32_eq : (box27686_0_gram366_run0.bind (run row27686Orientation.signs 17 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193)) = box27686_0_gram366_run32 := by decide +kernel

private theorem box27686_0_gram366_run : box27686_0_gram364_right.bind (run row27686Orientation.signs 49 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193819397839873a2739173807387a184718741973190318490b398917484938193978387a18091403198109174819397839173807380919871a371437197317031) = box27686_0_gram366_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193819397839873a2739173807387a184718741973190318490b398917484938193978387a18091403198109174819397839173807380919871a371437197317031 box27686_0_gram366_run0_eq (box27686_0_gram366_run32_eq)

def box27686_0_gram366 : Tree 12 := .close 49 0x52b6b573b273527375a1b2a1ba81b78187418490b398b1987194b1849174b793b193819397839873a2739173807387a184718741973190318490b398917484938193978387a18091403198109174819397839173807380919871a371437197317031
private theorem box27686_0_gram366_checked : box27686_0_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram366_run (by decide +kernel)

def box27686_0_gram364 : Tree 12 := .split 31 0x917387a191749783817387a19871973191749783817387a1817387a140319840849384738173807387a14371984084a743a78173807387a175a1a471a371 3 7 (45935119804611) box27686_0_gram365 box27686_0_gram366
private theorem box27686_0_gram364_checked : box27686_0_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram364_run box27686_0_gram364_left_eq box27686_0_gram364_right_eq box27686_0_gram365_checked box27686_0_gram366_checked

def box27686_0_gram362 : Tree 12 := .split 4 0x8471703121303210 1 10 (84995899205686) box27686_0_gram363 box27686_0_gram364
private theorem box27686_0_gram362_checked : box27686_0_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram361_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram362_run box27686_0_gram362_left_eq box27686_0_gram362_right_eq box27686_0_gram363_checked box27686_0_gram364_checked

private def box27686_0_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram361_right.bind (run row27686Orientation.signs 20 0x527332108173637221303210a2712130321021737653637287a15371213032108173217387a175a1))).map Grid.toRows)
private def box27686_0_gram367_run0 : Option (Grid 12) := box27686_0_gram367_run0Rows.map Grid.ofRows
private theorem box27686_0_gram367_run0_eq : (box27686_0_gram361_right.bind (run row27686Orientation.signs 20 0x527332108173637221303210a2712130321021737653637287a15371213032108173217387a175a1)) = box27686_0_gram367_run0 := by decide +kernel

private theorem box27686_0_gram367_run : box27686_0_gram361_right.bind (run row27686Orientation.signs 20 0x527332108173637221303210a2712130321021737653637287a15371213032108173217387a175a1) = box27686_0_gram367_run0 :=
  box27686_0_gram367_run0_eq

private def box27686_0_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram367_run0 0 0 1 10 (84995899205686) false).map Grid.toRows)
private def box27686_0_gram367_left : Option (Grid 12) := box27686_0_gram367_leftRows.map Grid.ofRows
private theorem box27686_0_gram367_left_eq : splitChild? row27686Orientation.signs box27686_0_gram367_run0 0 0 1 10 (84995899205686) false = box27686_0_gram367_left := by decide +kernel

private def box27686_0_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram367_run0 0 0 1 10 (84995899205686) true).map Grid.toRows)
private def box27686_0_gram367_right : Option (Grid 12) := box27686_0_gram367_rightRows.map Grid.ofRows
private theorem box27686_0_gram367_right_eq : splitChild? row27686Orientation.signs box27686_0_gram367_run0 0 0 1 10 (84995899205686) true = box27686_0_gram367_right := by decide +kernel

private def box27686_0_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram367_left.bind (run row27686Orientation.signs 22 0x218686a561a582736182856287a18571a621862161a582735273817387a1a62161a5817387a175a1a271a621))).map Grid.toRows)
private def box27686_0_gram368_run0 : Option (Grid 12) := box27686_0_gram368_run0Rows.map Grid.ofRows
private theorem box27686_0_gram368_run0_eq : (box27686_0_gram367_left.bind (run row27686Orientation.signs 22 0x218686a561a582736182856287a18571a621862161a582735273817387a1a62161a5817387a175a1a271a621)) = box27686_0_gram368_run0 := by decide +kernel

private theorem box27686_0_gram368_run : box27686_0_gram367_left.bind (run row27686Orientation.signs 22 0x218686a561a582736182856287a18571a621862161a582735273817387a1a62161a5817387a175a1a271a621) = box27686_0_gram368_run0 :=
  box27686_0_gram368_run0_eq

def box27686_0_gram368 : Tree 12 := .close 22 0x218686a561a582736182856287a18571a621862161a582735273817387a1a62161a5817387a175a1a271a621
private theorem box27686_0_gram368_checked : box27686_0_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram368_run (by decide +kernel)

private def box27686_0_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram367_right.bind (run row27686Orientation.signs 28 0x763276816371762163a86187a6856175857387a18671a621762161a5817387a15371a62161a58173a6537653635287a175a152a1a371a271))).map Grid.toRows)
private def box27686_0_gram369_run0 : Option (Grid 12) := box27686_0_gram369_run0Rows.map Grid.ofRows
private theorem box27686_0_gram369_run0_eq : (box27686_0_gram367_right.bind (run row27686Orientation.signs 28 0x763276816371762163a86187a6856175857387a18671a621762161a5817387a15371a62161a58173a6537653635287a175a152a1a371a271)) = box27686_0_gram369_run0 := by decide +kernel

private theorem box27686_0_gram369_run : box27686_0_gram367_right.bind (run row27686Orientation.signs 28 0x763276816371762163a86187a6856175857387a18671a621762161a5817387a15371a62161a58173a6537653635287a175a152a1a371a271) = box27686_0_gram369_run0 :=
  box27686_0_gram369_run0_eq

def box27686_0_gram369 : Tree 12 := .close 28 0x763276816371762163a86187a6856175857387a18671a621762161a5817387a15371a62161a58173a6537653635287a175a152a1a371a271
private theorem box27686_0_gram369_checked : box27686_0_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram369_run (by decide +kernel)

def box27686_0_gram367 : Tree 12 := .split 20 0x527332108173637221303210a2712130321021737653637287a15371213032108173217387a175a1 1 10 (84995899205686) box27686_0_gram368 box27686_0_gram369
private theorem box27686_0_gram367_checked : box27686_0_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram361_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram367_run box27686_0_gram367_left_eq box27686_0_gram367_right_eq box27686_0_gram368_checked box27686_0_gram369_checked

def box27686_0_gram361 : Tree 12 := .split 13 0x2173213032102173213032102173213032102173213032102173 1 7 (-37405218451169) box27686_0_gram362 box27686_0_gram367
private theorem box27686_0_gram361_checked : box27686_0_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram361_run box27686_0_gram361_left_eq box27686_0_gram361_right_eq box27686_0_gram362_checked box27686_0_gram367_checked

def box27686_0_gram357 : Tree 12 := .split 2 0xa273a371 3 7 (33778390474814) box27686_0_gram358 box27686_0_gram361
private theorem box27686_0_gram357_checked : box27686_0_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram349_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram357_run box27686_0_gram357_left_eq box27686_0_gram357_right_eq box27686_0_gram358_checked box27686_0_gram361_checked

def box27686_0_gram349 : Tree 12 := .split 2 0x32707031 1 10 (61200558828427) box27686_0_gram350 box27686_0_gram357
theorem box27686_0_gram349_checked : box27686_0_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram321_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram349_run box27686_0_gram349_left_eq box27686_0_gram349_right_eq box27686_0_gram350_checked box27686_0_gram357_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
