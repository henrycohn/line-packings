module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part62.Row30768Box249.Bounds

/-! # Motion replay on coherence interval 249
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box249_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram97_left.bind (run (encodedSigns sides) 2 0x43977310))).map Grid.toRows)
private def box249_gram98_run0 : Option (Grid 12) := box249_gram98_run0Rows.map Grid.ofRows
private theorem box249_gram98_run0_eq : (box249_gram97_left.bind (run (encodedSigns sides) 2 0x43977310)) = box249_gram98_run0 := by decide +kernel

private theorem box249_gram98_run : box249_gram97_left.bind (run (encodedSigns sides) 2 0x43977310) = box249_gram98_run0 :=
  box249_gram98_run0_eq

private def box249_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram98_run0 0 0 3 5 (-65058701601652) false).map Grid.toRows)
private def box249_gram98_left : Option (Grid 12) := box249_gram98_leftRows.map Grid.ofRows
private theorem box249_gram98_left_eq : splitChild? (encodedSigns sides) box249_gram98_run0 0 0 3 5 (-65058701601652) false = box249_gram98_left := by decide +kernel

private def box249_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram98_run0 0 0 3 5 (-65058701601652) true).map Grid.toRows)
private def box249_gram98_right : Option (Grid 12) := box249_gram98_rightRows.map Grid.ofRows
private theorem box249_gram98_right_eq : splitChild? (encodedSigns sides) box249_gram98_run0 0 0 3 5 (-65058701601652) true = box249_gram98_right := by decide +kernel

private def box249_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram98_left.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box249_gram99_run0 : Option (Grid 12) := box249_gram99_run0Rows.map Grid.ofRows
private theorem box249_gram99_run0_eq : (box249_gram98_left.bind (run (encodedSigns sides) 1 0x9853)) = box249_gram99_run0 := by decide +kernel

private theorem box249_gram99_run : box249_gram98_left.bind (run (encodedSigns sides) 1 0x9853) = box249_gram99_run0 :=
  box249_gram99_run0_eq

private def box249_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram99_run0 0 0 1 3 (50883155353234) false).map Grid.toRows)
private def box249_gram99_left : Option (Grid 12) := box249_gram99_leftRows.map Grid.ofRows
private theorem box249_gram99_left_eq : splitChild? (encodedSigns sides) box249_gram99_run0 0 0 1 3 (50883155353234) false = box249_gram99_left := by decide +kernel

private def box249_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram99_run0 0 0 1 3 (50883155353234) true).map Grid.toRows)
private def box249_gram99_right : Option (Grid 12) := box249_gram99_rightRows.map Grid.ofRows
private theorem box249_gram99_right_eq : splitChild? (encodedSigns sides) box249_gram99_run0 0 0 1 3 (50883155353234) true = box249_gram99_right := by decide +kernel

private def box249_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram99_left.bind (run (encodedSigns sides) 32 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831a73187317631753165318031403175903170975043978195809573947154879391839473917390739853a1436381735143515341504175314031731063104310))).map Grid.toRows)
private def box249_gram100_run0 : Option (Grid 12) := box249_gram100_run0Rows.map Grid.ofRows
private theorem box249_gram100_run0_eq : (box249_gram99_left.bind (run (encodedSigns sides) 32 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831a73187317631753165318031403175903170975043978195809573947154879391839473917390739853a1436381735143515341504175314031731063104310)) = box249_gram100_run0 := by decide +kernel

private def box249_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram100_run0.bind (run (encodedSigns sides) 32 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831))).map Grid.toRows)
private def box249_gram100_run32 : Option (Grid 12) := box249_gram100_run32Rows.map Grid.ofRows
private theorem box249_gram100_run32_eq : (box249_gram100_run0.bind (run (encodedSigns sides) 32 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831)) = box249_gram100_run32 := by decide +kernel

private def box249_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram100_run32.bind (run (encodedSigns sides) 14 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653))).map Grid.toRows)
private def box249_gram100_run64 : Option (Grid 12) := box249_gram100_run64Rows.map Grid.ofRows
private theorem box249_gram100_run64_eq : (box249_gram100_run32.bind (run (encodedSigns sides) 14 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653)) = box249_gram100_run64 := by decide +kernel

private theorem box249_gram100_run : box249_gram99_left.bind (run (encodedSigns sides) 78 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831a73187317631753165318031403175903170975043978195809573947154879391839473917390739853a1436381735143515341504175314031731063104310) = box249_gram100_run64 :=
  run_from_eq (encodedSigns sides) 32 46 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831a73187317631753165318031403175903170975043978195809573947154879391839473917390739853a1436381735143515341504175314031731063104310 box249_gram100_run0_eq (run_from_eq (encodedSigns sides) 32 14 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831 box249_gram100_run32_eq (box249_gram100_run64_eq))

def box249_gram100 : Tree 12 := .close 78 0x51b6b5a6b1a6b186a186b8a5b1a58195a685a57465a39173a863a653a15386726381a731763175316531b57091703170975073105310a18663a581957394b094a5747154879391739853a143708286726381b871537143515041a831a73187317631753165318031403175903170975043978195809573947154879391839473917390739853a1436381735143515341504175314031731063104310
private theorem box249_gram100_checked : box249_gram100.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram99_left = true :=
  Tree.checkToFrom_close_eq box249_gram100_run (by decide +kernel)

private def box249_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram99_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351))).map Grid.toRows)
private def box249_gram101_run0 : Option (Grid 12) := box249_gram101_run0Rows.map Grid.ofRows
private theorem box249_gram101_run0_eq : (box249_gram99_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351)) = box249_gram101_run0 := by decide +kernel

private theorem box249_gram101_run : box249_gram99_right.bind (run (encodedSigns sides) 7 0x6310809550414031918363814351) = box249_gram101_run0 :=
  box249_gram101_run0_eq

private def box249_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram101_run0 0 0 3 5 (-82535877613766) false).map Grid.toRows)
private def box249_gram101_left : Option (Grid 12) := box249_gram101_leftRows.map Grid.ofRows
private theorem box249_gram101_left_eq : splitChild? (encodedSigns sides) box249_gram101_run0 0 0 3 5 (-82535877613766) false = box249_gram101_left := by decide +kernel

private def box249_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram101_run0 0 0 3 5 (-82535877613766) true).map Grid.toRows)
private def box249_gram101_right : Option (Grid 12) := box249_gram101_rightRows.map Grid.ofRows
private theorem box249_gram101_right_eq : splitChild? (encodedSigns sides) box249_gram101_run0 0 0 3 5 (-82535877613766) true = box249_gram101_right := by decide +kernel

private def box249_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram101_left.bind (run (encodedSigns sides) 3 0x985381538053))).map Grid.toRows)
private def box249_gram102_run0 : Option (Grid 12) := box249_gram102_run0Rows.map Grid.ofRows
private theorem box249_gram102_run0_eq : (box249_gram101_left.bind (run (encodedSigns sides) 3 0x985381538053)) = box249_gram102_run0 := by decide +kernel

private theorem box249_gram102_run : box249_gram101_left.bind (run (encodedSigns sides) 3 0x985381538053) = box249_gram102_run0 :=
  box249_gram102_run0_eq

private def box249_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram102_run0 0 0 1 3 (61272558241139) false).map Grid.toRows)
private def box249_gram102_left : Option (Grid 12) := box249_gram102_leftRows.map Grid.ofRows
private theorem box249_gram102_left_eq : splitChild? (encodedSigns sides) box249_gram102_run0 0 0 1 3 (61272558241139) false = box249_gram102_left := by decide +kernel

private def box249_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram102_run0 0 0 1 3 (61272558241139) true).map Grid.toRows)
private def box249_gram102_right : Option (Grid 12) := box249_gram102_rightRows.map Grid.ofRows
private theorem box249_gram102_right_eq : splitChild? (encodedSigns sides) box249_gram102_run0 0 0 1 3 (61272558241139) true = box249_gram102_right := by decide +kernel

private def box249_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram102_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a1437082435160515041873175316531803140317310))).map Grid.toRows)
private def box249_gram103_run0 : Option (Grid 12) := box249_gram103_run0Rows.map Grid.ofRows
private theorem box249_gram103_run0_eq : (box249_gram102_left.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a1437082435160515041873175316531803140317310)) = box249_gram103_run0 := by decide +kernel

private def box249_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram103_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154))).map Grid.toRows)
private def box249_gram103_run32 : Option (Grid 12) := box249_gram103_run32Rows.map Grid.ofRows
private theorem box249_gram103_run32_eq : (box249_gram103_run0.bind (run (encodedSigns sides) 32 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154)) = box249_gram103_run32 := by decide +kernel

private def box249_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram103_run32.bind (run (encodedSigns sides) 20 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6))).map Grid.toRows)
private def box249_gram103_run64 : Option (Grid 12) := box249_gram103_run64Rows.map Grid.ofRows
private theorem box249_gram103_run64_eq : (box249_gram103_run32.bind (run (encodedSigns sides) 20 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6)) = box249_gram103_run64 := by decide +kernel

private theorem box249_gram103_run : box249_gram102_left.bind (run (encodedSigns sides) 84 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a1437082435160515041873175316531803140317310) = box249_gram103_run64 :=
  run_from_eq (encodedSigns sides) 32 52 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a1437082435160515041873175316531803140317310 box249_gram103_run0_eq (run_from_eq (encodedSigns sides) 32 20 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154 box249_gram103_run32_eq (box249_gram103_run64_eq))

def box249_gram103 : Tree 12 := .close 84 0xa9b69683a9539853a64363815341643143a6819563a4a574985391538672638153417631643143a6819563a486726381a731873176316431917043a6a186819563a47394715487937082867263819451a8318731763175316431759091708195a98563a473947154879390837082867263819451873176317531643180317590917063108195739471549083917391538053a1437082435160515041873175316531803140317310
private theorem box249_gram103_checked : box249_gram103.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram102_left = true :=
  Tree.checkToFrom_close_eq box249_gram103_run (by decide +kernel)

private def box249_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram102_right.bind (run (encodedSigns sides) 22 0x43a690836431803143a673a471546381a73175316431a950631081957394908360839153a053638143515031))).map Grid.toRows)
private def box249_gram104_run0 : Option (Grid 12) := box249_gram104_run0Rows.map Grid.ofRows
private theorem box249_gram104_run0_eq : (box249_gram102_right.bind (run (encodedSigns sides) 22 0x43a690836431803143a673a471546381a73175316431a950631081957394908360839153a053638143515031)) = box249_gram104_run0 := by decide +kernel

private theorem box249_gram104_run : box249_gram102_right.bind (run (encodedSigns sides) 22 0x43a690836431803143a673a471546381a73175316431a950631081957394908360839153a053638143515031) = box249_gram104_run0 :=
  box249_gram104_run0_eq

private def box249_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram104_run0 0 0 3 5 (-91274465619823) false).map Grid.toRows)
private def box249_gram104_left : Option (Grid 12) := box249_gram104_leftRows.map Grid.ofRows
private theorem box249_gram104_left_eq : splitChild? (encodedSigns sides) box249_gram104_run0 0 0 3 5 (-91274465619823) false = box249_gram104_left := by decide +kernel

private def box249_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram104_run0 0 0 3 5 (-91274465619823) true).map Grid.toRows)
private def box249_gram104_right : Option (Grid 12) := box249_gram104_rightRows.map Grid.ofRows
private theorem box249_gram104_right_eq : splitChild? (encodedSigns sides) box249_gram104_run0 0 0 3 5 (-91274465619823) true = box249_gram104_right := by decide +kernel

private def box249_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram104_left.bind (run (encodedSigns sides) 32 0x7154a8938793a953638175907310b8a9a574a9537082a73187317310a5747154a8937590b570a750b0a3b893a95370828731a031b3a5819573a47154879390839853a1539153a0538053a143435150317590))).map Grid.toRows)
private def box249_gram105_run0 : Option (Grid 12) := box249_gram105_run0Rows.map Grid.ofRows
private theorem box249_gram105_run0_eq : (box249_gram104_left.bind (run (encodedSigns sides) 32 0x7154a8938793a953638175907310b8a9a574a9537082a73187317310a5747154a8937590b570a750b0a3b893a95370828731a031b3a5819573a47154879390839853a1539153a0538053a143435150317590)) = box249_gram105_run0 := by decide +kernel

private def box249_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram105_run0.bind (run (encodedSigns sides) 9 0x7154a8938793a953638175907310b8a9a574))).map Grid.toRows)
private def box249_gram105_run32 : Option (Grid 12) := box249_gram105_run32Rows.map Grid.ofRows
private theorem box249_gram105_run32_eq : (box249_gram105_run0.bind (run (encodedSigns sides) 9 0x7154a8938793a953638175907310b8a9a574)) = box249_gram105_run32 := by decide +kernel

private theorem box249_gram105_run : box249_gram104_left.bind (run (encodedSigns sides) 41 0x7154a8938793a953638175907310b8a9a574a9537082a73187317310a5747154a8937590b570a750b0a3b893a95370828731a031b3a5819573a47154879390839853a1539153a0538053a143435150317590) = box249_gram105_run32 :=
  run_from_eq (encodedSigns sides) 32 9 0x7154a8938793a953638175907310b8a9a574a9537082a73187317310a5747154a8937590b570a750b0a3b893a95370828731a031b3a5819573a47154879390839853a1539153a0538053a143435150317590 box249_gram105_run0_eq (box249_gram105_run32_eq)

private def box249_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram105_run32 0 0 1 3 (66467259685092) false).map Grid.toRows)
private def box249_gram105_left : Option (Grid 12) := box249_gram105_leftRows.map Grid.ofRows
private theorem box249_gram105_left_eq : splitChild? (encodedSigns sides) box249_gram105_run32 0 0 1 3 (66467259685092) false = box249_gram105_left := by decide +kernel

private def box249_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? (encodedSigns sides) box249_gram105_run32 0 0 1 3 (66467259685092) true).map Grid.toRows)
private def box249_gram105_right : Option (Grid 12) := box249_gram105_rightRows.map Grid.ofRows
private theorem box249_gram105_right_eq : splitChild? (encodedSigns sides) box249_gram105_run32 0 0 1 3 (66467259685092) true = box249_gram105_right := by decide +kernel

private def box249_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram105_left.bind (run (encodedSigns sides) 32 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381b8619451a541873176316531a0314031b5907310b1a8b186a1868195b06573a463a471549153a1437082867243518731763175316531643180315031b5906310))).map Grid.toRows)
private def box249_gram106_run0 : Option (Grid 12) := box249_gram106_run0Rows.map Grid.ofRows
private theorem box249_gram106_run0_eq : (box249_gram105_left.bind (run (encodedSigns sides) 32 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381b8619451a541873176316531a0314031b5907310b1a8b186a1868195b06573a463a471549153a1437082867243518731763175316531643180315031b5906310)) = box249_gram106_run0 := by decide +kernel

private def box249_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram106_run0.bind (run (encodedSigns sides) 12 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381))).map Grid.toRows)
private def box249_gram106_run32 : Option (Grid 12) := box249_gram106_run32Rows.map Grid.ofRows
private theorem box249_gram106_run32_eq : (box249_gram106_run0.bind (run (encodedSigns sides) 12 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381)) = box249_gram106_run32 := by decide +kernel

private theorem box249_gram106_run : box249_gram105_left.bind (run (encodedSigns sides) 44 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381b8619451a541873176316531a0314031b5907310b1a8b186a1868195b06573a463a471549153a1437082867243518731763175316531643180315031b5906310) = box249_gram106_run32 :=
  run_from_eq (encodedSigns sides) 32 12 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381b8619451a541873176316531a0314031b5907310b1a8b186a1868195b06573a463a471549153a1437082867243518731763175316531643180315031b5906310 box249_gram106_run0_eq (box249_gram106_run32_eq)

def box249_gram106 : Tree 12 := .close 44 0x40a9a9b8b8a6b865a89365839083a9538672b891a6816381b8619451a541873176316531a0314031b5907310b1a8b186a1868195b06573a463a471549153a1437082867243518731763175316531643180315031b5906310
private theorem box249_gram106_checked : box249_gram106.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram105_left = true :=
  Tree.checkToFrom_close_eq box249_gram106_run (by decide +kernel)

private def box249_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram105_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b8916381a73187317631753165316431a03180314031b59075907310b1a8b186a1868195b06573a490839153a1437082867263814351873176316531803160315031))).map Grid.toRows)
private def box249_gram107_run0 : Option (Grid 12) := box249_gram107_run0Rows.map Grid.ofRows
private theorem box249_gram107_run0_eq : (box249_gram105_right.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b8916381a73187317631753165316431a03180314031b59075907310b1a8b186a1868195b06573a490839153a1437082867263814351873176316531803160315031)) = box249_gram107_run0 := by decide +kernel

private def box249_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram107_run0.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b891))).map Grid.toRows)
private def box249_gram107_run32 : Option (Grid 12) := box249_gram107_run32Rows.map Grid.ofRows
private theorem box249_gram107_run32_eq : (box249_gram107_run0.bind (run (encodedSigns sides) 32 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b891)) = box249_gram107_run32 := by decide +kernel

private def box249_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram107_run32.bind (run (encodedSigns sides) 14 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b590))).map Grid.toRows)
private def box249_gram107_run64 : Option (Grid 12) := box249_gram107_run64Rows.map Grid.ofRows
private theorem box249_gram107_run64_eq : (box249_gram107_run32.bind (run (encodedSigns sides) 14 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b590)) = box249_gram107_run64 := by decide +kernel

private theorem box249_gram107_run : box249_gram105_right.bind (run (encodedSigns sides) 78 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b8916381a73187317631753165316431a03180314031b59075907310b1a8b186a1868195b06573a490839153a1437082867263814351873176316531803160315031) = box249_gram107_run64 :=
  run_from_eq (encodedSigns sides) 32 46 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b8916381a73187317631753165316431a03180314031b59075907310b1a8b186a1868195b06573a490839153a1437082867263814351873176316531803160315031 box249_gram107_run0_eq (run_from_eq (encodedSigns sides) 32 14 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b891 box249_gram107_run32_eq (box249_gram107_run64_eq))

def box249_gram107 : Tree 12 := .close 78 0xa8b6b8a5a574b893a893a793a9538672a681b3718731763197b0b5907590b0a5819563a4a5747154a8939173a9537143708286726381b07176316431b5907590a7509750754087307310b186b06563a4a5747154908370828672b8916381a73187317631753165316431a03180314031b59075907310b1a8b186a1868195b06573a490839153a1437082867263814351873176316531803160315031
private theorem box249_gram107_checked : box249_gram107.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram105_right = true :=
  Tree.checkToFrom_close_eq box249_gram107_run (by decide +kernel)

def box249_gram105 : Tree 12 := .split 41 0x7154a8938793a953638175907310b8a9a574a9537082a73187317310a5747154a8937590b570a750b0a3b893a95370828731a031b3a5819573a47154879390839853a1539153a0538053a143435150317590 1 3 (66467259685092) box249_gram106 box249_gram107
private theorem box249_gram105_checked : box249_gram105.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram104_left = true :=
  Tree.checkToFrom_split_eq box249_gram105_run box249_gram105_left_eq box249_gram105_right_eq box249_gram106_checked box249_gram107_checked

private def box249_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram104_right.bind (run (encodedSigns sides) 32 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6819573a463a47394b094a56471549083985391538053a143708243518731753165316431503140317590))).map Grid.toRows)
private def box249_gram108_run0 : Option (Grid 12) := box249_gram108_run0Rows.map Grid.ofRows
private theorem box249_gram108_run0_eq : (box249_gram104_right.bind (run (encodedSigns sides) 32 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6819573a463a47394b094a56471549083985391538053a143708243518731753165316431503140317590)) = box249_gram108_run0 := by decide +kernel

private def box249_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram108_run0.bind (run (encodedSigns sides) 32 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a95370828672))).map Grid.toRows)
private def box249_gram108_run32 : Option (Grid 12) := box249_gram108_run32Rows.map Grid.ofRows
private theorem box249_gram108_run32_eq : (box249_gram108_run0.bind (run (encodedSigns sides) 32 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a95370828672)) = box249_gram108_run32 := by decide +kernel

private def box249_gram108_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram108_run32.bind (run (encodedSigns sides) 16 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b065))).map Grid.toRows)
private def box249_gram108_run64 : Option (Grid 12) := box249_gram108_run64Rows.map Grid.ofRows
private theorem box249_gram108_run64_eq : (box249_gram108_run32.bind (run (encodedSigns sides) 16 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b065)) = box249_gram108_run64 := by decide +kernel

private theorem box249_gram108_run : box249_gram104_right.bind (run (encodedSigns sides) 80 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6819573a463a47394b094a56471549083985391538053a143708243518731753165316431503140317590) = box249_gram108_run64 :=
  run_from_eq (encodedSigns sides) 32 48 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6819573a463a47394b094a56471549083985391538053a143708243518731753165316431503140317590 box249_gram108_run0_eq (run_from_eq (encodedSigns sides) 32 16 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a95370828672 box249_gram108_run32_eq (box249_gram108_run64_eq))

def box249_gram108 : Tree 12 := .close 80 0x43b6b4a6b3a5a564b4a3a643638164516531b590b3a965a843a68195b365b06563a4a57491a3a893a953a153867263815041a731873176317531653164314031b570731065a843a6a1868195b06573a463a4a5747154a8939173a953708286725041a7318731763175316531643140317590b57043a6819573a463a47394b094a56471549083985391538053a143708243518731753165316431503140317590
private theorem box249_gram108_checked : box249_gram108.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram104_right = true :=
  Tree.checkToFrom_close_eq box249_gram108_run (by decide +kernel)

def box249_gram104 : Tree 12 := .split 22 0x43a690836431803143a673a471546381a73175316431a950631081957394908360839153a053638143515031 3 5 (-91274465619823) box249_gram105 box249_gram108
private theorem box249_gram104_checked : box249_gram104.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram102_right = true :=
  Tree.checkToFrom_split_eq box249_gram104_run box249_gram104_left_eq box249_gram104_right_eq box249_gram105_checked box249_gram108_checked

def box249_gram102 : Tree 12 := .split 3 0x985381538053 1 3 (61272558241139) box249_gram103 box249_gram104
private theorem box249_gram102_checked : box249_gram102.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram101_left = true :=
  Tree.checkToFrom_split_eq box249_gram102_run box249_gram102_left_eq box249_gram102_right_eq box249_gram103_checked box249_gram104_checked

private def box249_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram101_right.bind (run (encodedSigns sides) 32 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165319170439763a560a573a4a57471549153a731753165317590631060a5a98563a473947154918390839853a153a0538053a143435175316531))).map Grid.toRows)
private def box249_gram109_run0 : Option (Grid 12) := box249_gram109_run0Rows.map Grid.ofRows
private theorem box249_gram109_run0_eq : (box249_gram101_right.bind (run (encodedSigns sides) 32 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165319170439763a560a573a4a57471549153a731753165317590631060a5a98563a473947154918390839853a153a0538053a143435175316531)) = box249_gram109_run0 := by decide +kernel

private def box249_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram109_run0.bind (run (encodedSigns sides) 32 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153))).map Grid.toRows)
private def box249_gram109_run32 : Option (Grid 12) := box249_gram109_run32Rows.map Grid.ofRows
private theorem box249_gram109_run32_eq : (box249_gram109_run0.bind (run (encodedSigns sides) 32 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153)) = box249_gram109_run32 := by decide +kernel

private def box249_gram109_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram109_run32.bind (run (encodedSigns sides) 12 0x93a8a9b6a6859685a865a574a893a9539653867287a16381))).map Grid.toRows)
private def box249_gram109_run64 : Option (Grid 12) := box249_gram109_run64Rows.map Grid.ofRows
private theorem box249_gram109_run64_eq : (box249_gram109_run32.bind (run (encodedSigns sides) 12 0x93a8a9b6a6859685a865a574a893a9539653867287a16381)) = box249_gram109_run64 := by decide +kernel

private theorem box249_gram109_run : box249_gram101_right.bind (run (encodedSigns sides) 76 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165319170439763a560a573a4a57471549153a731753165317590631060a5a98563a473947154918390839853a153a0538053a143435175316531) = box249_gram109_run64 :=
  run_from_eq (encodedSigns sides) 32 44 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165319170439763a560a573a4a57471549153a731753165317590631060a5a98563a473947154918390839853a153a0538053a143435175316531 box249_gram109_run0_eq (run_from_eq (encodedSigns sides) 32 12 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a153 box249_gram109_run32_eq (box249_gram109_run64_eq))

def box249_gram109 : Tree 12 := .close 76 0x93a8a9b6a6859685a865a574a893a9539653867287a1638176317531653165a8a18663a58195a574715491a3a893a953a153867287a173a1a73187317631753165319170a18663a5819573a4a5747154a893a793a953a15370627631753165319170439763a560a573a4a57471549153a731753165317590631060a5a98563a473947154918390839853a153a0538053a143435175316531
private theorem box249_gram109_checked : box249_gram109.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram101_right = true :=
  Tree.checkToFrom_close_eq box249_gram109_run (by decide +kernel)

def box249_gram101 : Tree 12 := .split 7 0x6310809550414031918363814351 3 5 (-82535877613766) box249_gram102 box249_gram109
private theorem box249_gram101_checked : box249_gram101.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram99_right = true :=
  Tree.checkToFrom_split_eq box249_gram101_run box249_gram101_left_eq box249_gram101_right_eq box249_gram102_checked box249_gram109_checked

def box249_gram99 : Tree 12 := .split 1 0x9853 1 3 (50883155353234) box249_gram100 box249_gram101
private theorem box249_gram99_checked : box249_gram99.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram98_left = true :=
  Tree.checkToFrom_split_eq box249_gram99_run box249_gram99_left_eq box249_gram99_right_eq box249_gram100_checked box249_gram101_checked

private def box249_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box249_gram98_right.bind (run (encodedSigns sides) 1 0x9853))).map Grid.toRows)
private def box249_gram110_run0 : Option (Grid 12) := box249_gram110_run0Rows.map Grid.ofRows
private theorem box249_gram110_run0_eq : (box249_gram98_right.bind (run (encodedSigns sides) 1 0x9853)) = box249_gram110_run0 := by decide +kernel

private theorem box249_gram110_run : box249_gram98_right.bind (run (encodedSigns sides) 1 0x9853) = box249_gram110_run0 :=
  box249_gram110_run0_eq

def box249_gram110 : Tree 12 := .close 1 0x9853
private theorem box249_gram110_checked : box249_gram110.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram98_right = true :=
  Tree.checkToFrom_close_eq box249_gram110_run (by decide +kernel)

def box249_gram98 : Tree 12 := .split 2 0x43977310 3 5 (-65058701601652) box249_gram99 box249_gram110
theorem box249_gram98_checked : box249_gram98.checkToFrom (encodedSigns sides) (finish box249Bounds) box249_gram97_left = true :=
  Tree.checkToFrom_split_eq box249_gram98_run box249_gram98_left_eq box249_gram98_right_eq box249_gram99_checked box249_gram110_checked

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
