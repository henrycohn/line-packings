module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box251.Bounds

/-! # Motion replay on coherence interval 251
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box251_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram99_left.bind (run (encodedSigns sides) 4 0x4397739443517310))).map Grid.toRows)
private def box251_gram100_run0 : Option (Grid 12) := box251_gram100_run0Rows.map Grid.ofRows
private theorem box251_gram100_run0_eq : (box251_gram99_left.bind (run (encodedSigns sides) 4 0x4397739443517310)) = box251_gram100_run0 := by decide +kernel

private theorem box251_gram100_run : box251_gram99_left.bind (run (encodedSigns sides) 4 0x4397739443517310) = box251_gram100_run0 :=
  box251_gram100_run0_eq

private def box251_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram100_run0 0 0 3 5 (-65107591185175) false).map Grid.toRows)
private def box251_gram100_left : Option (Grid 12) := box251_gram100_leftRows.map Grid.ofRows
private theorem box251_gram100_left_eq : splitChild? (encodedSigns sides) box251_gram100_run0 0 0 3 5 (-65107591185175) false = box251_gram100_left := by decide +kernel

private def box251_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram100_run0 0 0 3 5 (-65107591185175) true).map Grid.toRows)
private def box251_gram100_right : Option (Grid 12) := box251_gram100_rightRows.map Grid.ofRows
private theorem box251_gram100_right_eq : splitChild? (encodedSigns sides) box251_gram100_run0 0 0 3 5 (-65107591185175) true = box251_gram100_right := by decide +kernel

private def box251_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram100_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box251_gram101_run0 : Option (Grid 12) := box251_gram101_run0Rows.map Grid.ofRows
private theorem box251_gram101_run0_eq : (box251_gram100_left.bind (run (encodedSigns sides) 1 0x9853)) = box251_gram101_run0 := by decide +kernel

private theorem box251_gram101_run : box251_gram100_left.bind (run (encodedSigns sides) 1 0x9853) = box251_gram101_run0 :=
  box251_gram101_run0_eq

private def box251_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram101_run0 0 0 1 3 (50986002729271) false).map Grid.toRows)
private def box251_gram101_left : Option (Grid 12) := box251_gram101_leftRows.map Grid.ofRows
private theorem box251_gram101_left_eq : splitChild? (encodedSigns sides) box251_gram101_run0 0 0 1 3 (50986002729271) false = box251_gram101_left := by decide +kernel

private def box251_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram101_run0 0 0 1 3 (50986002729271) true).map Grid.toRows)
private def box251_gram101_right : Option (Grid 12) := box251_gram101_rightRows.map Grid.ofRows
private theorem box251_gram101_right_eq : splitChild? (encodedSigns sides) box251_gram101_run0 0 0 1 3 (50986002729271) true = box251_gram101_right := by decide +kernel

private def box251_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram101_left.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310))).map Grid.toRows)
private def box251_gram102_run0 : Option (Grid 12) := box251_gram102_run0Rows.map Grid.ofRows
private theorem box251_gram102_run0_eq : (box251_gram101_left.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310)) = box251_gram102_run0 := by decide +kernel

private def box251_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram102_run0.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041))).map Grid.toRows)
private def box251_gram102_run32 : Option (Grid 12) := box251_gram102_run32Rows.map Grid.ofRows
private theorem box251_gram102_run32_eq : (box251_gram102_run0.bind (run (encodedSigns sides) 32 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041)) = box251_gram102_run32 := by decide +kernel

private def box251_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram102_run32.bind (run (encodedSigns sides) 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a153))).map Grid.toRows)
private def box251_gram102_run64 : Option (Grid 12) := box251_gram102_run64Rows.map Grid.ofRows
private theorem box251_gram102_run64_eq : (box251_gram102_run32.bind (run (encodedSigns sides) 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a153)) = box251_gram102_run64 := by decide +kernel

private theorem box251_gram102_run : box251_gram101_left.bind (run (encodedSigns sides) 84 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310) = box251_gram102_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310 box251_gram102_run0_eq (run_from_eq (encodedSigns sides) 32 20 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041 box251_gram102_run32_eq (box251_gram102_run64_eq))

def box251_gram102 : Tree 12 := .close 84 0x31b6b3a6b1a6b186a186b8a586a563a58195a685b865b365a57465a3a7939173a863a953a653a15386726381735153417631753165317590b57091703170975073104310409763a581957394b094a974a57471548793917390739853708286726381537143515041a731873176317531653180314031759031709750819580957394a1747154879391839473907398539743a1436381735143515341504175314031731063104310
private theorem box251_gram102_checked : box251_gram102.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram101_left = true :=
  Tree.checkToFrom_close_eq box251_gram102_run (by decide +kernel)

private def box251_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351))).map Grid.toRows)
private def box251_gram103_run0 : Option (Grid 12) := box251_gram103_run0Rows.map Grid.ofRows
private theorem box251_gram103_run0_eq : (box251_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351)) = box251_gram103_run0 := by decide +kernel

private theorem box251_gram103_run : box251_gram101_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351) = box251_gram103_run0 :=
  box251_gram103_run0_eq

private def box251_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram103_run0 0 0 3 5 (-82542061198670) false).map Grid.toRows)
private def box251_gram103_left : Option (Grid 12) := box251_gram103_leftRows.map Grid.ofRows
private theorem box251_gram103_left_eq : splitChild? (encodedSigns sides) box251_gram103_run0 0 0 3 5 (-82542061198670) false = box251_gram103_left := by decide +kernel

private def box251_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram103_run0 0 0 3 5 (-82542061198670) true).map Grid.toRows)
private def box251_gram103_right : Option (Grid 12) := box251_gram103_rightRows.map Grid.ofRows
private theorem box251_gram103_right_eq : splitChild? (encodedSigns sides) box251_gram103_run0 0 0 3 5 (-82542061198670) true = box251_gram103_right := by decide +kernel

private def box251_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram103_left.bind (run (encodedSigns sides) 7 0x6381759081959083985391538053))).map Grid.toRows)
private def box251_gram104_run0 : Option (Grid 12) := box251_gram104_run0Rows.map Grid.ofRows
private theorem box251_gram104_run0_eq : (box251_gram103_left.bind (run (encodedSigns sides) 7 0x6381759081959083985391538053)) = box251_gram104_run0 := by decide +kernel

private theorem box251_gram104_run : box251_gram103_left.bind (run (encodedSigns sides) 7 0x6381759081959083985391538053) = box251_gram104_run0 :=
  box251_gram104_run0_eq

private def box251_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram104_run0 0 0 1 3 (61359678514815) false).map Grid.toRows)
private def box251_gram104_left : Option (Grid 12) := box251_gram104_leftRows.map Grid.ofRows
private theorem box251_gram104_left_eq : splitChild? (encodedSigns sides) box251_gram104_run0 0 0 1 3 (61359678514815) false = box251_gram104_left := by decide +kernel

private def box251_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram104_run0 0 0 1 3 (61359678514815) true).map Grid.toRows)
private def box251_gram104_right : Option (Grid 12) := box251_gram104_rightRows.map Grid.ofRows
private theorem box251_gram104_right_eq : splitChild? (encodedSigns sides) box251_gram104_run0 0 0 1 3 (61359678514815) true = box251_gram104_right := by decide +kernel

private def box251_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram104_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a143708260814351504187317531803140317310))).map Grid.toRows)
private def box251_gram105_run0 : Option (Grid 12) := box251_gram105_run0Rows.map Grid.ofRows
private theorem box251_gram105_run0_eq : (box251_gram104_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a143708260814351504187317531803140317310)) = box251_gram105_run0 := by decide +kernel

private def box251_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram105_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a47394))).map Grid.toRows)
private def box251_gram105_run32 : Option (Grid 12) := box251_gram105_run32Rows.map Grid.ofRows
private theorem box251_gram105_run32_eq : (box251_gram105_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a47394)) = box251_gram105_run32 := by decide +kernel

private def box251_gram105_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram105_run32.bind (run (encodedSigns sides) 27 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a68195))).map Grid.toRows)
private def box251_gram105_run64 : Option (Grid 12) := box251_gram105_run64Rows.map Grid.ofRows
private theorem box251_gram105_run64_eq : (box251_gram105_run32.bind (run (encodedSigns sides) 27 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a68195)) = box251_gram105_run64 := by decide +kernel

private theorem box251_gram105_run : box251_gram104_left.bind (run (encodedSigns sides) 91 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a143708260814351504187317531803140317310) = box251_gram105_run64 :=
  run_from_eq (encodedSigns sides) 32 59 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a143708260814351504187317531803140317310 box251_gram105_run0_eq (run_from_eq (encodedSigns sides) 32 27 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a47394 box251_gram105_run32_eq (box251_gram105_run64_eq))

def box251_gram105 : Tree 12 := .close 91 0xa9b69683a9539853a64386726381534187317631643143a6819573a463a4879398539153867263815341873176316431917043a6819563a47082867263818731763164318031917043a6819563a47394a57471547082867263819451a7318731763175316431803175909170a1868195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a143708260814351504187317531803140317310
private theorem box251_gram105_checked : box251_gram105.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram104_left = true :=
  Tree.checkToFrom_close_eq box251_gram105_run (by decide +kernel)

private def box251_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram104_right.bind (run (encodedSigns sides) 8 0x43a664316310a9857394608363814351))).map Grid.toRows)
private def box251_gram106_run0 : Option (Grid 12) := box251_gram106_run0Rows.map Grid.ofRows
private theorem box251_gram106_run0_eq : (box251_gram104_right.bind (run (encodedSigns sides) 8 0x43a664316310a9857394608363814351)) = box251_gram106_run0 := by decide +kernel

private theorem box251_gram106_run : box251_gram104_right.bind (run (encodedSigns sides) 8 0x43a664316310a9857394608363814351) = box251_gram106_run0 :=
  box251_gram106_run0_eq

private def box251_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram106_run0 0 0 3 5 (-91259296205418) false).map Grid.toRows)
private def box251_gram106_left : Option (Grid 12) := box251_gram106_leftRows.map Grid.ofRows
private theorem box251_gram106_left_eq : splitChild? (encodedSigns sides) box251_gram106_run0 0 0 3 5 (-91259296205418) false = box251_gram106_left := by decide +kernel

private def box251_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram106_run0 0 0 3 5 (-91259296205418) true).map Grid.toRows)
private def box251_gram106_right : Option (Grid 12) := box251_gram106_rightRows.map Grid.ofRows
private theorem box251_gram106_right_eq : splitChild? (encodedSigns sides) box251_gram106_run0 0 0 3 5 (-91259296205418) true = box251_gram106_right := by decide +kernel

private def box251_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram106_left.bind (run (encodedSigns sides) 32 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310b0657154b590759070828731b065715475316531b5907590b570b3a5b0a5819573a47154879390839853a1539153a0538053a143b0714351a731753160315031))).map Grid.toRows)
private def box251_gram107_run0 : Option (Grid 12) := box251_gram107_run0Rows.map Grid.ofRows
private theorem box251_gram107_run0_eq : (box251_gram106_left.bind (run (encodedSigns sides) 32 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310b0657154b590759070828731b065715475316531b5907590b570b3a5b0a5819573a47154879390839853a1539153a0538053a143b0714351a731753160315031)) = box251_gram107_run0 := by decide +kernel

private def box251_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram107_run0.bind (run (encodedSigns sides) 15 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310))).map Grid.toRows)
private def box251_gram107_run32 : Option (Grid 12) := box251_gram107_run32Rows.map Grid.ofRows
private theorem box251_gram107_run32_eq : (box251_gram107_run0.bind (run (encodedSigns sides) 15 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310)) = box251_gram107_run32 := by decide +kernel

private theorem box251_gram107_run : box251_gram106_left.bind (run (encodedSigns sides) 47 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310b0657154b590759070828731b065715475316531b5907590b570b3a5b0a5819573a47154879390839853a1539153a0538053a143b0714351a731753160315031) = box251_gram107_run32 :=
  run_from_eq (encodedSigns sides) 32 15 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310b0657154b590759070828731b065715475316531b5907590b570b3a5b0a5819573a47154879390839853a1539153a0538053a143b0714351a731753160315031 box251_gram107_run0_eq (box251_gram107_run32_eq)

private def box251_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram107_run32 0 0 1 3 (66546516407587) false).map Grid.toRows)
private def box251_gram107_left : Option (Grid 12) := box251_gram107_leftRows.map Grid.ofRows
private theorem box251_gram107_left_eq : splitChild? (encodedSigns sides) box251_gram107_run32 0 0 1 3 (66546516407587) false = box251_gram107_left := by decide +kernel

private def box251_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box251_gram107_run32 0 0 1 3 (66546516407587) true).map Grid.toRows)
private def box251_gram107_right : Option (Grid 12) := box251_gram107_rightRows.map Grid.ofRows
private theorem box251_gram107_right_eq : splitChild? (encodedSigns sides) box251_gram107_run32 0 0 1 3 (66546516407587) true = box251_gram107_right := by decide +kernel

private def box251_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram107_left.bind (run (encodedSigns sides) 32 0xa183a8b1b861b1a8b186a1868195b865a89365839173a9538672b8916381b861873176316531b5907310b1a8b1868195b06573a463a4a574715490839153a1437082867243518731763175316531643180315031b5906310))).map Grid.toRows)
private def box251_gram108_run0 : Option (Grid 12) := box251_gram108_run0Rows.map Grid.ofRows
private theorem box251_gram108_run0_eq : (box251_gram107_left.bind (run (encodedSigns sides) 32 0xa183a8b1b861b1a8b186a1868195b865a89365839173a9538672b8916381b861873176316531b5907310b1a8b1868195b06573a463a4a574715490839153a1437082867243518731763175316531643180315031b5906310)) = box251_gram108_run0 := by decide +kernel

private def box251_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram108_run0.bind (run (encodedSigns sides) 12 0xa183a8b1b861b1a8b186a1868195b865a89365839173a953))).map Grid.toRows)
private def box251_gram108_run32 : Option (Grid 12) := box251_gram108_run32Rows.map Grid.ofRows
private theorem box251_gram108_run32_eq : (box251_gram108_run0.bind (run (encodedSigns sides) 12 0xa183a8b1b861b1a8b186a1868195b865a89365839173a953)) = box251_gram108_run32 := by decide +kernel

private theorem box251_gram108_run : box251_gram107_left.bind (run (encodedSigns sides) 44 0xa183a8b1b861b1a8b186a1868195b865a89365839173a9538672b8916381b861873176316531b5907310b1a8b1868195b06573a463a4a574715490839153a1437082867243518731763175316531643180315031b5906310) = box251_gram108_run32 :=
  run_from_eq (encodedSigns sides) 32 12 0xa183a8b1b861b1a8b186a1868195b865a89365839173a9538672b8916381b861873176316531b5907310b1a8b1868195b06573a463a4a574715490839153a1437082867243518731763175316531643180315031b5906310 box251_gram108_run0_eq (box251_gram108_run32_eq)

def box251_gram108 : Tree 12 := .close 44 0xa183a8b1b861b1a8b186a1868195b865a89365839173a9538672b8916381b861873176316531b5907310b1a8b1868195b06573a463a4a574715490839153a1437082867243518731763175316531643180315031b5906310
private theorem box251_gram108_checked : box251_gram108.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram107_left = true :=
  Tree.checkToFrom_close_eq box251_gram108_run (by decide +kernel)

private def box251_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram107_right.bind (run (encodedSigns sides) 32 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a731873176317590975075407310b186a186a5747154908370828672b89187317631753180314031a7507310b1a8b186819573a49153a143a043708286726381435187317631803150314031))).map Grid.toRows)
private def box251_gram109_run0 : Option (Grid 12) := box251_gram109_run0Rows.map Grid.ofRows
private theorem box251_gram109_run0_eq : (box251_gram107_right.bind (run (encodedSigns sides) 32 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a731873176317590975075407310b186a186a5747154908370828672b89187317631753180314031a7507310b1a8b186819573a49153a143a043708286726381435187317631803150314031)) = box251_gram109_run0 := by decide +kernel

private def box251_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram109_run0.bind (run (encodedSigns sides) 32 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a73187317631759097507540))).map Grid.toRows)
private def box251_gram109_run32 : Option (Grid 12) := box251_gram109_run32Rows.map Grid.ofRows
private theorem box251_gram109_run32_eq : (box251_gram109_run0.bind (run (encodedSigns sides) 32 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a73187317631759097507540)) = box251_gram109_run32 := by decide +kernel

private def box251_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram109_run32.bind (run (encodedSigns sides) 2 0xb1a8a8b6))).map Grid.toRows)
private def box251_gram109_run64 : Option (Grid 12) := box251_gram109_run64Rows.map Grid.ofRows
private theorem box251_gram109_run64_eq : (box251_gram109_run32.bind (run (encodedSigns sides) 2 0xb1a8a8b6)) = box251_gram109_run64 := by decide +kernel

private theorem box251_gram109_run : box251_gram107_right.bind (run (encodedSigns sides) 66 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a731873176317590975075407310b186a186a5747154908370828672b89187317631753180314031a7507310b1a8b186819573a49153a143a043708286726381435187317631803150314031) = box251_gram109_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a731873176317590975075407310b186a186a5747154908370828672b89187317631753180314031a7507310b1a8b186819573a49153a143a043708286726381435187317631803150314031 box251_gram109_run0_eq (run_from_eq (encodedSigns sides) 32 2 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a73187317631759097507540 box251_gram109_run32_eq (box251_gram109_run64_eq))

def box251_gram109 : Tree 12 := .close 66 0xb1a8a8b6b8a6b186b8a58195a574a893a7939173a9538672a681b87187317631b5907540731076baa5747154a893a95370828672a681b071a731873176317590975075407310b186a186a5747154908370828672b89187317631753180314031a7507310b1a8b186819573a49153a143a043708286726381435187317631803150314031
private theorem box251_gram109_checked : box251_gram109.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram107_right = true :=
  Tree.checkToFrom_close_eq box251_gram109_run (by decide +kernel)

def box251_gram107 : Tree 12 := .split 47 0xb065b893b590b8a9b3a9b065a893a953b590b065a574b893a731b5907310b0657154b590759070828731b065715475316531b5907590b570b3a5b0a5819573a47154879390839853a1539153a0538053a143b0714351a731753160315031 1 3 (66546516407587) box251_gram108 box251_gram109
private theorem box251_gram107_checked : box251_gram107.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram106_left = true :=
  Tree.checkToFrom_split_eq box251_gram107_run box251_gram107_left_eq box251_gram107_right_eq box251_gram108_checked box251_gram109_checked

private def box251_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram106_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431731043a6a186819563a4a5747154917370828672a73187317631753164317590819573a463a4739471549083a853985391538053a1434351a731753164315031))).map Grid.toRows)
private def box251_gram110_run0 : Option (Grid 12) := box251_gram110_run0Rows.map Grid.ofRows
private theorem box251_gram110_run0_eq : (box251_gram106_right.bind (run (encodedSigns sides) 32 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431731043a6a186819563a4a5747154917370828672a73187317631753164317590819573a463a4739471549083a853985391538053a1434351a731753164315031)) = box251_gram110_run0 := by decide +kernel

private def box251_gram110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram110_run0.bind (run (encodedSigns sides) 27 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431))).map Grid.toRows)
private def box251_gram110_run32 : Option (Grid 12) := box251_gram110_run32Rows.map Grid.ofRows
private theorem box251_gram110_run32_eq : (box251_gram110_run0.bind (run (encodedSigns sides) 27 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431)) = box251_gram110_run32 := by decide +kernel

private theorem box251_gram110_run : box251_gram106_right.bind (run (encodedSigns sides) 59 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431731043a6a186819563a4a5747154917370828672a73187317631753164317590819573a463a4739471549083a853985391538053a1434351a731753164315031) = box251_gram110_run32 :=
  run_from_eq (encodedSigns sides) 32 27 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431731043a6a186819563a4a5747154917370828672a73187317631753164317590819573a463a4739471549083a853985391538053a1434351a731753164315031 box251_gram110_run0_eq (box251_gram110_run32_eq)

def box251_gram110 : Tree 12 := .close 59 0xa9b69683a953a64386726381645187317631653165a843a6819573a463a4a57491a3a893a953a15386726381a7318731763175316431731043a6a186819563a4a5747154917370828672a73187317631753164317590819573a463a4739471549083a853985391538053a1434351a731753164315031
private theorem box251_gram110_checked : box251_gram110.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram106_right = true :=
  Tree.checkToFrom_close_eq box251_gram110_run (by decide +kernel)

def box251_gram106 : Tree 12 := .split 8 0x43a664316310a9857394608363814351 3 5 (-91259296205418) box251_gram107 box251_gram110
private theorem box251_gram106_checked : box251_gram106.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram104_right = true :=
  Tree.checkToFrom_split_eq box251_gram106_run box251_gram106_left_eq box251_gram106_right_eq box251_gram107_checked box251_gram110_checked

def box251_gram104 : Tree 12 := .split 7 0x6381759081959083985391538053 1 3 (61359678514815) box251_gram105 box251_gram106
private theorem box251_gram104_checked : box251_gram104.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram103_left = true :=
  Tree.checkToFrom_split_eq box251_gram104_run box251_gram104_left_eq box251_gram104_right_eq box251_gram105_checked box251_gram106_checked

private def box251_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram103_right.bind (run (encodedSigns sides) 32 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b5709170439763a560a5a98573a4b094a574715490839153805370625041a7317631753140317590631060a5b39473947154918390839853a153a0538053a143435175316531))).map Grid.toRows)
private def box251_gram111_run0 : Option (Grid 12) := box251_gram111_run0Rows.map Grid.ofRows
private theorem box251_gram111_run0_eq : (box251_gram103_right.bind (run (encodedSigns sides) 32 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b5709170439763a560a5a98573a4b094a574715490839153805370625041a7317631753140317590631060a5b39473947154918390839853a153a0538053a143435175316531)) = box251_gram111_run0 := by decide +kernel

private def box251_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram111_run0.bind (run (encodedSigns sides) 32 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b57091704397))).map Grid.toRows)
private def box251_gram111_run32 : Option (Grid 12) := box251_gram111_run32Rows.map Grid.ofRows
private theorem box251_gram111_run32_eq : (box251_gram111_run0.bind (run (encodedSigns sides) 32 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b57091704397)) = box251_gram111_run32 := by decide +kernel

private def box251_gram111_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram111_run32.bind (run (encodedSigns sides) 31 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893))).map Grid.toRows)
private def box251_gram111_run64 : Option (Grid 12) := box251_gram111_run64Rows.map Grid.ofRows
private theorem box251_gram111_run64_eq : (box251_gram111_run32.bind (run (encodedSigns sides) 31 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893)) = box251_gram111_run64 := by decide +kernel

private theorem box251_gram111_run : box251_gram103_right.bind (run (encodedSigns sides) 95 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b5709170439763a560a5a98573a4b094a574715490839153805370625041a7317631753140317590631060a5b39473947154918390839853a153a0538053a143435175316531) = box251_gram111_run64 :=
  run_from_eq (encodedSigns sides) 32 63 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b5709170439763a560a5a98573a4b094a574715490839153805370625041a7317631753140317590631060a5b39473947154918390839853a153a0538053a143435175316531 box251_gram111_run0_eq (run_from_eq (encodedSigns sides) 32 31 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b57091704397 box251_gram111_run32_eq (box251_gram111_run64_eq))

def box251_gram111 : Tree 12 := .close 95 0x85b9b8a9b5a8b598a9b6b8a686a5a6859685a865a574a8939683a953867287a1a731763175316531b570b8a965a8a18663a58195a574715491a3b893a893a953a1537082867287a173a1a73187317631753165319170b3a9a18663a58195b06573a4a5747154a893a793a953a15370627631753165317590b5709170439763a560a5a98573a4b094a574715490839153805370625041a7317631753140317590631060a5b39473947154918390839853a153a0538053a143435175316531
private theorem box251_gram111_checked : box251_gram111.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram103_right = true :=
  Tree.checkToFrom_close_eq box251_gram111_run (by decide +kernel)

def box251_gram103 : Tree 12 := .split 7 0x6310809550414031918363814351 3 5 (-82542061198670) box251_gram104 box251_gram111
private theorem box251_gram103_checked : box251_gram103.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram101_right = true :=
  Tree.checkToFrom_split_eq box251_gram103_run box251_gram103_left_eq box251_gram103_right_eq box251_gram104_checked box251_gram111_checked

def box251_gram101 : Tree 12 := .split 1 0x9853 1 3 (50986002729271) box251_gram102 box251_gram103
private theorem box251_gram101_checked : box251_gram101.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram100_left = true :=
  Tree.checkToFrom_split_eq box251_gram101_run box251_gram101_left_eq box251_gram101_right_eq box251_gram102_checked box251_gram103_checked

private def box251_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box251_gram100_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box251_gram112_run0 : Option (Grid 12) := box251_gram112_run0Rows.map Grid.ofRows
private theorem box251_gram112_run0_eq : (box251_gram100_right.bind (run (encodedSigns sides) 1 0x9853)) = box251_gram112_run0 := by decide +kernel

private theorem box251_gram112_run : box251_gram100_right.bind (run (encodedSigns sides) 1 0x9853) = box251_gram112_run0 :=
  box251_gram112_run0_eq

def box251_gram112 : Tree 12 := .close 1 0x9853
private theorem box251_gram112_checked : box251_gram112.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram100_right = true :=
  Tree.checkToFrom_close_eq box251_gram112_run (by decide +kernel)

def box251_gram100 : Tree 12 := .split 4 0x4397739443517310 3 5 (-65107591185175) box251_gram101 box251_gram112
theorem box251_gram100_checked : box251_gram100.checkToFrom (encodedSigns sides) (finish box251Bounds) box251_gram99_left = true :=
  Tree.checkToFrom_split_eq box251_gram100_run box251_gram100_left_eq box251_gram100_right_eq box251_gram101_checked box251_gram112_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
