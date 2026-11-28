module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box250.Bounds

/-! # Motion replay on coherence interval 250
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box250_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram99_left.bind (run (encodedSigns sides) 6 0x439773947154435175317310))).map Grid.toRows)
private def box250_gram100_run0 : Option (Grid 12) := box250_gram100_run0Rows.map Grid.ofRows
private theorem box250_gram100_run0_eq : (box250_gram99_left.bind (run (encodedSigns sides) 6 0x439773947154435175317310)) = box250_gram100_run0 := by decide +kernel

private theorem box250_gram100_run : box250_gram99_left.bind (run (encodedSigns sides) 6 0x439773947154435175317310) = box250_gram100_run0 :=
  box250_gram100_run0_eq

private def box250_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram100_run0 0 0 3 5 (-65083149099724) false).map Grid.toRows)
private def box250_gram100_left : Option (Grid 12) := box250_gram100_leftRows.map Grid.ofRows
private theorem box250_gram100_left_eq : splitChild? (encodedSigns sides) box250_gram100_run0 0 0 3 5 (-65083149099724) false = box250_gram100_left := by decide +kernel

private def box250_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram100_run0 0 0 3 5 (-65083149099724) true).map Grid.toRows)
private def box250_gram100_right : Option (Grid 12) := box250_gram100_rightRows.map Grid.ofRows
private theorem box250_gram100_right_eq : splitChild? (encodedSigns sides) box250_gram100_run0 0 0 3 5 (-65083149099724) true = box250_gram100_right := by decide +kernel

private def box250_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram100_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box250_gram101_run0 : Option (Grid 12) := box250_gram101_run0Rows.map Grid.ofRows
private theorem box250_gram101_run0_eq : (box250_gram100_left.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram101_run0 := by decide +kernel

private theorem box250_gram101_run : box250_gram100_left.bind (run (encodedSigns sides) 1 0x9853) = box250_gram101_run0 :=
  box250_gram101_run0_eq

private def box250_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram101_run0 0 0 1 3 (50934579299520) false).map Grid.toRows)
private def box250_gram101_left : Option (Grid 12) := box250_gram101_leftRows.map Grid.ofRows
private theorem box250_gram101_left_eq : splitChild? (encodedSigns sides) box250_gram101_run0 0 0 1 3 (50934579299520) false = box250_gram101_left := by decide +kernel

private def box250_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram101_run0 0 0 1 3 (50934579299520) true).map Grid.toRows)
private def box250_gram101_right : Option (Grid 12) := box250_gram101_rightRows.map Grid.ofRows
private theorem box250_gram101_right_eq : splitChild? (encodedSigns sides) box250_gram101_run0 0 0 1 3 (50934579299520) true = box250_gram101_right := by decide +kernel

private def box250_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram101_left.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310))).map Grid.toRows)
private def box250_gram102_run0 : Option (Grid 12) := box250_gram102_run0Rows.map Grid.ofRows
private theorem box250_gram102_run0_eq : (box250_gram101_left.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310)) = box250_gram102_run0 := by decide +kernel

private def box250_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram102_run0.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041))).map Grid.toRows)
private def box250_gram102_run32 : Option (Grid 12) := box250_gram102_run32Rows.map Grid.ofRows
private theorem box250_gram102_run32_eq : (box250_gram102_run0.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041)) = box250_gram102_run32 := by decide +kernel

private def box250_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram102_run32.bind (run (encodedSigns sides) 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653))).map Grid.toRows)
private def box250_gram102_run64 : Option (Grid 12) := box250_gram102_run64Rows.map Grid.ofRows
private theorem box250_gram102_run64_eq : (box250_gram102_run32.bind (run (encodedSigns sides) 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653)) = box250_gram102_run64 := by decide +kernel

private theorem box250_gram102_run : box250_gram101_left.bind (run (encodedSigns sides) 84 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310) = box250_gram102_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310 box250_gram102_run0_eq (run_from_eq (encodedSigns sides) 32 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041 box250_gram102_run32_eq (box250_gram102_run64_eq))

def box250_gram102 : Tree 12 := .close 84 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a9539853a653a15386726381735153417631753165317590b5709170317097504310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310
private theorem box250_gram102_checked : box250_gram102.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram101_left = true :=
  Tree.checkToFrom_close_eq box250_gram102_run (by decide +kernel)

private def box250_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351))).map Grid.toRows)
private def box250_gram103_run0 : Option (Grid 12) := box250_gram103_run0Rows.map Grid.ofRows
private theorem box250_gram103_run0_eq : (box250_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351)) = box250_gram103_run0 := by decide +kernel

private theorem box250_gram103_run : box250_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351) = box250_gram103_run0 :=
  box250_gram103_run0_eq

private def box250_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram103_run0 0 0 3 5 (-82538975274315) false).map Grid.toRows)
private def box250_gram103_left : Option (Grid 12) := box250_gram103_leftRows.map Grid.ofRows
private theorem box250_gram103_left_eq : splitChild? (encodedSigns sides) box250_gram103_run0 0 0 3 5 (-82538975274315) false = box250_gram103_left := by decide +kernel

private def box250_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram103_run0 0 0 3 5 (-82538975274315) true).map Grid.toRows)
private def box250_gram103_right : Option (Grid 12) := box250_gram103_rightRows.map Grid.ofRows
private theorem box250_gram103_right_eq : splitChild? (encodedSigns sides) box250_gram103_run0 0 0 3 5 (-82538975274315) true = box250_gram103_right := by decide +kernel

private def box250_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram103_left.bind (run (encodedSigns sides) 5 0x75908195985391539053))).map Grid.toRows)
private def box250_gram104_run0 : Option (Grid 12) := box250_gram104_run0Rows.map Grid.ofRows
private theorem box250_gram104_run0_eq : (box250_gram103_left.bind (run (encodedSigns sides) 5 0x75908195985391539053)) = box250_gram104_run0 := by decide +kernel

private theorem box250_gram104_run : box250_gram103_left.bind (run (encodedSigns sides) 5 0x75908195985391539053) = box250_gram104_run0 :=
  box250_gram104_run0_eq

private def box250_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram104_run0 0 0 1 3 (61316120574009) false).map Grid.toRows)
private def box250_gram104_left : Option (Grid 12) := box250_gram104_leftRows.map Grid.ofRows
private theorem box250_gram104_left_eq : splitChild? (encodedSigns sides) box250_gram104_run0 0 0 1 3 (61316120574009) false = box250_gram104_left := by decide +kernel

private def box250_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram104_run0 0 0 1 3 (61316120574009) true).map Grid.toRows)
private def box250_gram104_right : Option (Grid 12) := box250_gram104_rightRows.map Grid.ofRows
private theorem box250_gram104_right_eq : splitChild? (encodedSigns sides) box250_gram104_run0 0 0 1 3 (61316120574009) true = box250_gram104_right := by decide +kernel

private def box250_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram104_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a73187317631643180319170a1868195739471548793708286726381945187317631753180317590917063108195a98573947154908391739153a1437082608143518731753180317310))).map Grid.toRows)
private def box250_gram105_run0 : Option (Grid 12) := box250_gram105_run0Rows.map Grid.ofRows
private theorem box250_gram105_run0_eq : (box250_gram104_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a73187317631643180319170a1868195739471548793708286726381945187317631753180317590917063108195a98573947154908391739153a1437082608143518731753180317310)) = box250_gram105_run0 := by decide +kernel

private def box250_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram105_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a7318731763164318031))).map Grid.toRows)
private def box250_gram105_run32 : Option (Grid 12) := box250_gram105_run32Rows.map Grid.ofRows
private theorem box250_gram105_run32_eq : (box250_gram105_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a7318731763164318031)) = box250_gram105_run32 := by decide +kernel

private def box250_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram105_run32.bind (run (encodedSigns sides) 16 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a574))).map Grid.toRows)
private def box250_gram105_run64 : Option (Grid 12) := box250_gram105_run64Rows.map Grid.ofRows
private theorem box250_gram105_run64_eq : (box250_gram105_run32.bind (run (encodedSigns sides) 16 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a574)) = box250_gram105_run64 := by decide +kernel

private theorem box250_gram105_run : box250_gram104_left.bind (run (encodedSigns sides) 80 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a73187317631643180319170a1868195739471548793708286726381945187317631753180317590917063108195a98573947154908391739153a1437082608143518731753180317310) = box250_gram105_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a73187317631643180319170a1868195739471548793708286726381945187317631753180317590917063108195a98573947154908391739153a1437082608143518731753180317310 box250_gram105_run0_eq (run_from_eq (encodedSigns sides) 32 16 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a7318731763164318031 box250_gram105_run32_eq (box250_gram105_run64_eq))

def box250_gram105 : Tree 12 := .close 80 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4a5748793985391538672638153417631643143a6819563a47394867263819451873176316431917043a6819563a473947082867263819451a73187317631643180319170a1868195739471548793708286726381945187317631753180317590917063108195a98573947154908391739153a1437082608143518731753180317310
private theorem box250_gram105_checked : box250_gram105.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram104_left = true :=
  Tree.checkToFrom_close_eq box250_gram105_run (by decide +kernel)

private def box250_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram104_right.bind (run (encodedSigns sides) 19 0x43a673a4b0947154a7317531643140317590a95063109083a053a14363816081435180315031))).map Grid.toRows)
private def box250_gram106_run0 : Option (Grid 12) := box250_gram106_run0Rows.map Grid.ofRows
private theorem box250_gram106_run0_eq : (box250_gram104_right.bind (run (encodedSigns sides) 19 0x43a673a4b0947154a7317531643140317590a95063109083a053a14363816081435180315031)) = box250_gram106_run0 := by decide +kernel

private theorem box250_gram106_run : box250_gram104_right.bind (run (encodedSigns sides) 19 0x43a673a4b0947154a7317531643140317590a95063109083a053a14363816081435180315031) = box250_gram106_run0 :=
  box250_gram106_run0_eq

private def box250_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram106_run0 0 0 3 5 (-91266888361610) false).map Grid.toRows)
private def box250_gram106_left : Option (Grid 12) := box250_gram106_leftRows.map Grid.ofRows
private theorem box250_gram106_left_eq : splitChild? (encodedSigns sides) box250_gram106_run0 0 0 3 5 (-91266888361610) false = box250_gram106_left := by decide +kernel

private def box250_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram106_run0 0 0 3 5 (-91266888361610) true).map Grid.toRows)
private def box250_gram106_right : Option (Grid 12) := box250_gram106_rightRows.map Grid.ofRows
private theorem box250_gram106_right_eq : splitChild? (encodedSigns sides) box250_gram106_run0 0 0 3 5 (-91266888361610) true = box250_gram106_right := by decide +kernel

private def box250_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram106_left.bind (run (encodedSigns sides) 32 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a95370828672873176316531b59075907310b065a574715470826381759087937082a73187316031b3a5819573a4739490839853a15391538053a14343515031b570))).map Grid.toRows)
private def box250_gram107_run0 : Option (Grid 12) := box250_gram107_run0Rows.map Grid.ofRows
private theorem box250_gram107_run0_eq : (box250_gram106_left.bind (run (encodedSigns sides) 32 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a95370828672873176316531b59075907310b065a574715470826381759087937082a73187316031b3a5819573a4739490839853a15391538053a14343515031b570)) = box250_gram107_run0 := by decide +kernel

private def box250_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram107_run0.bind (run (encodedSigns sides) 18 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a953))).map Grid.toRows)
private def box250_gram107_run32 : Option (Grid 12) := box250_gram107_run32Rows.map Grid.ofRows
private theorem box250_gram107_run32_eq : (box250_gram107_run0.bind (run (encodedSigns sides) 18 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a953)) = box250_gram107_run32 := by decide +kernel

private theorem box250_gram107_run : box250_gram106_left.bind (run (encodedSigns sides) 50 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a95370828672873176316531b59075907310b065a574715470826381759087937082a73187316031b3a5819573a4739490839853a15391538053a14343515031b570) = box250_gram107_run32 :=
  run_from_eq (encodedSigns sides) 32 18 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a95370828672873176316531b59075907310b065a574715470826381759087937082a73187316031b3a5819573a4739490839853a15391538053a14343515031b570 box250_gram107_run0_eq (box250_gram107_run32_eq)

private def box250_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram107_run32 0 0 1 3 (66506891211254) false).map Grid.toRows)
private def box250_gram107_left : Option (Grid 12) := box250_gram107_leftRows.map Grid.ofRows
private theorem box250_gram107_left_eq : splitChild? (encodedSigns sides) box250_gram107_run32 0 0 1 3 (66506891211254) false = box250_gram107_left := by decide +kernel

private def box250_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box250_gram107_run32 0 0 1 3 (66506891211254) true).map Grid.toRows)
private def box250_gram107_right : Option (Grid 12) := box250_gram107_rightRows.map Grid.ofRows
private theorem box250_gram107_right_eq : splitChild? (encodedSigns sides) box250_gram107_run32 0 0 1 3 (66506891211254) true = box250_gram107_right := by decide +kernel

private def box250_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram107_left.bind (run (encodedSigns sides) 32 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861a541a7318731763175316531a031b5907310b1a8b186a1868195b06573a463a4715490839153a1437082867243518731763175316531643180315031b5906310))).map Grid.toRows)
private def box250_gram108_run0 : Option (Grid 12) := box250_gram108_run0Rows.map Grid.ofRows
private theorem box250_gram108_run0_eq : (box250_gram107_left.bind (run (encodedSigns sides) 32 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861a541a7318731763175316531a031b5907310b1a8b186a1868195b06573a463a4715490839153a1437082867243518731763175316531643180315031b5906310)) = box250_gram108_run0 := by decide +kernel

private def box250_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram108_run0.bind (run (encodedSigns sides) 13 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861))).map Grid.toRows)
private def box250_gram108_run32 : Option (Grid 12) := box250_gram108_run32Rows.map Grid.ofRows
private theorem box250_gram108_run32_eq : (box250_gram108_run0.bind (run (encodedSigns sides) 13 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861)) = box250_gram108_run32 := by decide +kernel

private theorem box250_gram108_run : box250_gram107_left.bind (run (encodedSigns sides) 45 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861a541a7318731763175316531a031b5907310b1a8b186a1868195b06573a463a4715490839153a1437082867243518731763175316531643180315031b5906310) = box250_gram108_run32 :=
  run_from_eq (encodedSigns sides) 32 13 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861a541a7318731763175316531a031b5907310b1a8b186a1868195b06573a463a4715490839153a1437082867243518731763175316531643180315031b5906310 box250_gram108_run0_eq (box250_gram108_run32_eq)

def box250_gram108 : Tree 12 := .close 45 0x50a9a9b8b8a6b865a574a8936583a9538672b891a6816381b861a541a7318731763175316531a031b5907310b1a8b186a1868195b06573a463a4715490839153a1437082867243518731763175316531643180315031b5906310
private theorem box250_gram108_checked : box250_gram108.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram107_left = true :=
  Tree.checkToFrom_close_eq box250_gram108_run (by decide +kernel)

private def box250_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram107_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310b186a186a5747154908370828672b891a731873176317531803140317310b1a8b186a186819573a49153a1437082867263814351873176318031503173106310))).map Grid.toRows)
private def box250_gram109_run0 : Option (Grid 12) := box250_gram109_run0Rows.map Grid.ofRows
private theorem box250_gram109_run0_eq : (box250_gram107_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310b186a186a5747154908370828672b891a731873176317531803140317310b1a8b186a186819573a49153a1437082867263814351873176318031503173106310)) = box250_gram109_run0 := by decide +kernel

private def box250_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram109_run0.bind (run (encodedSigns sides) 27 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310))).map Grid.toRows)
private def box250_gram109_run32 : Option (Grid 12) := box250_gram109_run32Rows.map Grid.ofRows
private theorem box250_gram109_run32_eq : (box250_gram109_run0.bind (run (encodedSigns sides) 27 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310)) = box250_gram109_run32 := by decide +kernel

private theorem box250_gram109_run : box250_gram107_right.bind (run (encodedSigns sides) 59 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310b186a186a5747154908370828672b891a731873176317531803140317310b1a8b186a186819573a49153a1437082867263814351873176318031503173106310) = box250_gram109_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310b186a186a5747154908370828672b891a731873176317531803140317310b1a8b186a186819573a49153a1437082867263814351873176318031503173106310 box250_gram109_run0_eq (box250_gram109_run32_eq)

def box250_gram109 : Tree 12 := .close 59 0xa8b6b8a5a5748672a681b871a73187317631b59075907540731076ba7154a893a95370828672a681b071a73187317631759075407310b186a186a5747154908370828672b891a731873176317531803140317310b1a8b186a186819573a49153a1437082867263814351873176318031503173106310
private theorem box250_gram109_checked : box250_gram109.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram107_right = true :=
  Tree.checkToFrom_close_eq box250_gram109_run (by decide +kernel)

def box250_gram107 : Tree 12 := .split 50 0x7310b8a9b0657154b893a8938793a953a574a731b59075907310a186b0657154a893a95370828672873176316531b59075907310b065a574715470826381759087937082a73187316031b3a5819573a4739490839853a15391538053a14343515031b570 1 3 (66506891211254) box250_gram108 box250_gram109
private theorem box250_gram107_checked : box250_gram107.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram106_left = true :=
  Tree.checkToFrom_split_eq box250_gram107_run box250_gram107_left_eq box250_gram107_right_eq box250_gram108_checked box250_gram109_checked

private def box250_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram106_right.bind (run (encodedSigns sides) 32 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6a1868195b06573a463a47394a5647154a8939083a953985391538053a14370824351873175316531643160315031b5709450))).map Grid.toRows)
private def box250_gram110_run0 : Option (Grid 12) := box250_gram110_run0Rows.map Grid.ofRows
private theorem box250_gram110_run0_eq : (box250_gram106_right.bind (run (encodedSigns sides) 32 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6a1868195b06573a463a47394a5647154a8939083a953985391538053a14370824351873175316531643160315031b5709450)) = box250_gram110_run0 := by decide +kernel

private def box250_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram110_run0.bind (run (encodedSigns sides) 32 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a73187317631))).map Grid.toRows)
private def box250_gram110_run32 : Option (Grid 12) := box250_gram110_run32Rows.map Grid.ofRows
private theorem box250_gram110_run32_eq : (box250_gram110_run0.bind (run (encodedSigns sides) 32 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a73187317631)) = box250_gram110_run32 := by decide +kernel

private def box250_gram110_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram110_run32.bind (run (encodedSigns sides) 17 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a574))).map Grid.toRows)
private def box250_gram110_run64 : Option (Grid 12) := box250_gram110_run64Rows.map Grid.ofRows
private theorem box250_gram110_run64_eq : (box250_gram110_run32.bind (run (encodedSigns sides) 17 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a574)) = box250_gram110_run64 := by decide +kernel

private theorem box250_gram110_run : box250_gram106_right.bind (run (encodedSigns sides) 81 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6a1868195b06573a463a47394a5647154a8939083a953985391538053a14370824351873175316531643160315031b5709450) = box250_gram110_run64 :=
  run_from_eq (encodedSigns sides) 32 49 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6a1868195b06573a463a47394a5647154a8939083a953985391538053a14370824351873175316531643160315031b5709450 box250_gram110_run0_eq (run_from_eq (encodedSigns sides) 32 17 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a73187317631 box250_gram110_run32_eq (box250_gram110_run64_eq))

def box250_gram110 : Tree 12 := .close 81 0x94b6b4a69485b4a396838463a643638164516531b3a965a843a68195b36563a4a57491a3a893a953a15386726381a73187317631753165316431b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6a1868195b06573a463a47394a5647154a8939083a953985391538053a14370824351873175316531643160315031b5709450
private theorem box250_gram110_checked : box250_gram110.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram106_right = true :=
  Tree.checkToFrom_close_eq box250_gram110_run (by decide +kernel)

def box250_gram106 : Tree 12 := .split 19 0x43a673a4b0947154a7317531643140317590a95063109083a053a14363816081435180315031 3 5 (-91266888361610) box250_gram107 box250_gram110
private theorem box250_gram106_checked : box250_gram106.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram104_right = true :=
  Tree.checkToFrom_split_eq box250_gram106_run box250_gram106_left_eq box250_gram106_right_eq box250_gram107_checked box250_gram110_checked

def box250_gram104 : Tree 12 := .split 5 0x75908195985391539053 1 3 (61316120574009) box250_gram105 box250_gram106
private theorem box250_gram104_checked : box250_gram104.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram103_left = true :=
  Tree.checkToFrom_split_eq box250_gram104_run box250_gram104_left_eq box250_gram104_right_eq box250_gram105_checked box250_gram106_checked

private def box250_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram103_right.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153706276317531653175909170439763a560a5a98573a4a574715490839153805370625041a7317631753140317590631060a57394715491839083a1538153a0538053a143435175316531))).map Grid.toRows)
private def box250_gram111_run0 : Option (Grid 12) := box250_gram111_run0Rows.map Grid.ofRows
private theorem box250_gram111_run0_eq : (box250_gram103_right.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153706276317531653175909170439763a560a5a98573a4a574715490839153805370625041a7317631753140317590631060a57394715491839083a1538153a0538053a143435175316531)) = box250_gram111_run0 := by decide +kernel

private def box250_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram111_run0.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165317590))).map Grid.toRows)
private def box250_gram111_run32 : Option (Grid 12) := box250_gram111_run32Rows.map Grid.ofRows
private theorem box250_gram111_run32_eq : (box250_gram111_run0.bind (run (encodedSigns sides) 32 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165317590)) = box250_gram111_run32 := by decide +kernel

private def box250_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram111_run32.bind (run (encodedSigns sides) 21 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a186))).map Grid.toRows)
private def box250_gram111_run64 : Option (Grid 12) := box250_gram111_run64Rows.map Grid.ofRows
private theorem box250_gram111_run64_eq : (box250_gram111_run32.bind (run (encodedSigns sides) 21 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a186)) = box250_gram111_run64 := by decide +kernel

private theorem box250_gram111_run : box250_gram103_right.bind (run (encodedSigns sides) 85 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153706276317531653175909170439763a560a5a98573a4a574715490839153805370625041a7317631753140317590631060a57394715491839083a1538153a0538053a143435175316531) = box250_gram111_run64 :=
  run_from_eq (encodedSigns sides) 32 53 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153706276317531653175909170439763a560a5a98573a4a574715490839153805370625041a7317631753140317590631060a57394715491839083a1538153a0538053a143435175316531 box250_gram111_run0_eq (run_from_eq (encodedSigns sides) 32 21 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165317590 box250_gram111_run32_eq (box250_gram111_run64_eq))

def box250_gram111 : Tree 12 := .close 85 0x50a9a097a9b6a7b6a586a6859685a574a893a9539653a0537082867287a1a73176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153706276317531653175909170439763a560a5a98573a4a574715490839153805370625041a7317631753140317590631060a57394715491839083a1538153a0538053a143435175316531
private theorem box250_gram111_checked : box250_gram111.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram103_right = true :=
  Tree.checkToFrom_close_eq box250_gram111_run (by decide +kernel)

def box250_gram103 : Tree 12 := .split 7 0x6310809550414031918363814351 3 5 (-82538975274315) box250_gram104 box250_gram111
private theorem box250_gram103_checked : box250_gram103.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram101_right = true :=
  Tree.checkToFrom_split_eq box250_gram103_run box250_gram103_left_eq box250_gram103_right_eq box250_gram104_checked box250_gram111_checked

def box250_gram101 : Tree 12 := .split 1 0x9853 1 3 (50934579299520) box250_gram102 box250_gram103
private theorem box250_gram101_checked : box250_gram101.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram100_left = true :=
  Tree.checkToFrom_split_eq box250_gram101_run box250_gram101_left_eq box250_gram101_right_eq box250_gram102_checked box250_gram103_checked

private def box250_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box250_gram100_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box250_gram112_run0 : Option (Grid 12) := box250_gram112_run0Rows.map Grid.ofRows
private theorem box250_gram112_run0_eq : (box250_gram100_right.bind (run (encodedSigns sides) 1 0x9853)) = box250_gram112_run0 := by decide +kernel

private theorem box250_gram112_run : box250_gram100_right.bind (run (encodedSigns sides) 1 0x9853) = box250_gram112_run0 :=
  box250_gram112_run0_eq

def box250_gram112 : Tree 12 := .close 1 0x9853
private theorem box250_gram112_checked : box250_gram112.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram100_right = true :=
  Tree.checkToFrom_close_eq box250_gram112_run (by decide +kernel)

def box250_gram100 : Tree 12 := .split 6 0x439773947154435175317310 3 5 (-65083149099724) box250_gram101 box250_gram112
theorem box250_gram100_checked : box250_gram100.checkToFrom (encodedSigns sides) (finish box250Bounds) box250_gram99_left = true :=
  Tree.checkToFrom_split_eq box250_gram100_run box250_gram100_left_eq box250_gram100_right_eq box250_gram101_checked box250_gram112_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
