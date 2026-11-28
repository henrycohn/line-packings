module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box02.Bounds

/-! # Gram checks for row 12112 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_2_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram103_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_2_gram104_run0 : Option (Grid 12) := box12112_2_gram104_run0Rows.map Grid.ofRows
private theorem box12112_2_gram104_run0_eq : (box12112_2_gram103_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_2_gram104_run0 := by decide +kernel

private theorem box12112_2_gram104_run : box12112_2_gram103_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_2_gram104_run0 :=
  box12112_2_gram104_run0_eq

private def box12112_2_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram104_run0 0 0 2 3 (46007444856263) false).map Grid.toRows)
private def box12112_2_gram104_left : Option (Grid 12) := box12112_2_gram104_leftRows.map Grid.ofRows
private theorem box12112_2_gram104_left_eq : splitChild? row12112Orientation.signs box12112_2_gram104_run0 0 0 2 3 (46007444856263) false = box12112_2_gram104_left := by decide +kernel

private def box12112_2_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram104_run0 0 0 2 3 (46007444856263) true).map Grid.toRows)
private def box12112_2_gram104_right : Option (Grid 12) := box12112_2_gram104_rightRows.map Grid.ofRows
private theorem box12112_2_gram104_right_eq : splitChild? row12112Orientation.signs box12112_2_gram104_run0 0 0 2 3 (46007444856263) true = box12112_2_gram104_right := by decide +kernel

private def box12112_2_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram104_left.bind (run row12112Orientation.signs 2 0x86322130))).map Grid.toRows)
private def box12112_2_gram105_run0 : Option (Grid 12) := box12112_2_gram105_run0Rows.map Grid.ofRows
private theorem box12112_2_gram105_run0_eq : (box12112_2_gram104_left.bind (run row12112Orientation.signs 2 0x86322130)) = box12112_2_gram105_run0 := by decide +kernel

private theorem box12112_2_gram105_run : box12112_2_gram104_left.bind (run row12112Orientation.signs 2 0x86322130) = box12112_2_gram105_run0 :=
  box12112_2_gram105_run0_eq

private def box12112_2_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram105_run0 0 0 3 6 (-14002409233223) false).map Grid.toRows)
private def box12112_2_gram105_left : Option (Grid 12) := box12112_2_gram105_leftRows.map Grid.ofRows
private theorem box12112_2_gram105_left_eq : splitChild? row12112Orientation.signs box12112_2_gram105_run0 0 0 3 6 (-14002409233223) false = box12112_2_gram105_left := by decide +kernel

private def box12112_2_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram105_run0 0 0 3 6 (-14002409233223) true).map Grid.toRows)
private def box12112_2_gram105_right : Option (Grid 12) := box12112_2_gram105_rightRows.map Grid.ofRows
private theorem box12112_2_gram105_right_eq : splitChild? row12112Orientation.signs box12112_2_gram105_run0 0 0 3 6 (-14002409233223) true = box12112_2_gram105_right := by decide +kernel

private def box12112_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram105_left.bind (run row12112Orientation.signs 2 0x76838632))).map Grid.toRows)
private def box12112_2_gram106_run0 : Option (Grid 12) := box12112_2_gram106_run0Rows.map Grid.ofRows
private theorem box12112_2_gram106_run0_eq : (box12112_2_gram105_left.bind (run row12112Orientation.signs 2 0x76838632)) = box12112_2_gram106_run0 := by decide +kernel

private theorem box12112_2_gram106_run : box12112_2_gram105_left.bind (run row12112Orientation.signs 2 0x76838632) = box12112_2_gram106_run0 :=
  box12112_2_gram106_run0_eq

private def box12112_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram106_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram106_left : Option (Grid 12) := box12112_2_gram106_leftRows.map Grid.ofRows
private theorem box12112_2_gram106_left_eq : splitChild? row12112Orientation.signs box12112_2_gram106_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram106_left := by decide +kernel

private def box12112_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram106_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram106_right : Option (Grid 12) := box12112_2_gram106_rightRows.map Grid.ofRows
private theorem box12112_2_gram106_right_eq : splitChild? row12112Orientation.signs box12112_2_gram106_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram106_right := by decide +kernel

private def box12112_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram106_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163806250628491907160314031958043106598439861977695936590658193978372839183865353827632653281327132613280327032603290714031958032806130213065984398609872859365906572836532803270326032907195807580328091769076728570857283918381326132803270326032907190317580328093657283506386539582538291726052653280327032603232802130659892867285728375638653538290626052653280326032328092857683508286328032))).map Grid.toRows)
private def box12112_2_gram107_run0 : Option (Grid 12) := box12112_2_gram107_run0Rows.map Grid.ofRows
private theorem box12112_2_gram107_run0_eq : (box12112_2_gram106_left.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163806250628491907160314031958043106598439861977695936590658193978372839183865353827632653281327132613280327032603290714031958032806130213065984398609872859365906572836532803270326032907195807580328091769076728570857283918381326132803270326032907190317580328093657283506386539582538291726052653280327032603232802130659892867285728375638653538290626052653280326032328092857683508286328032)) = box12112_2_gram107_run0 := by decide +kernel

private def box12112_2_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram107_run0.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b2769176769592857285936592837283718376326532613264814381849095807580213032108196906521638062506284919071603140319580431065984398619776959365906581939783728391838653538276326532813271326132803270326032907140319580328061302130659843986098728593659065728365328032703260329071958075803280917690767285708572839183813261328032703260329071903175803280))).map Grid.toRows)
private def box12112_2_gram107_run32 : Option (Grid 12) := box12112_2_gram107_run32Rows.map Grid.ofRows
private theorem box12112_2_gram107_run32_eq : (box12112_2_gram107_run0.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b2769176769592857285936592837283718376326532613264814381849095807580213032108196906521638062506284919071603140319580431065984398619776959365906581939783728391838653538276326532813271326132803270326032907140319580328061302130659843986098728593659065728365328032703260329071958075803280917690767285708572839183813261328032703260329071903175803280)) = box12112_2_gram107_run32 := by decide +kernel

private def box12112_2_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram107_run32.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b27691767695928572859365928372837183763265326132648143818490958075802130321081969065216380625062849190716031403195804310659843986197769593659065819397837283918386535382763265328132713261328032703260329071403195803280))).map Grid.toRows)
private def box12112_2_gram107_run64 : Option (Grid 12) := box12112_2_gram107_run64Rows.map Grid.ofRows
private theorem box12112_2_gram107_run64_eq : (box12112_2_gram107_run32.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b27691767695928572859365928372837183763265326132648143818490958075802130321081969065216380625062849190716031403195804310659843986197769593659065819397837283918386535382763265328132713261328032703260329071403195803280)) = box12112_2_gram107_run64 := by decide +kernel

private def box12112_2_gram107_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram107_run64.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163))).map Grid.toRows)
private def box12112_2_gram107_run96 : Option (Grid 12) := box12112_2_gram107_run96Rows.map Grid.ofRows
private theorem box12112_2_gram107_run96_eq : (box12112_2_gram107_run64.bind (run row12112Orientation.signs 32 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163)) = box12112_2_gram107_run96 := by decide +kernel

private def box12112_2_gram107_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram107_run96.bind (run row12112Orientation.signs 5 0xb4a5b5a4b56354635382))).map Grid.toRows)
private def box12112_2_gram107_run128 : Option (Grid 12) := box12112_2_gram107_run128Rows.map Grid.ofRows
private theorem box12112_2_gram107_run128_eq : (box12112_2_gram107_run96.bind (run row12112Orientation.signs 5 0xb4a5b5a4b56354635382)) = box12112_2_gram107_run128 := by decide +kernel

private theorem box12112_2_gram107_run : box12112_2_gram106_left.bind (run row12112Orientation.signs 133 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163806250628491907160314031958043106598439861977695936590658193978372839183865353827632653281327132613280327032603290714031958032806130213065984398609872859365906572836532803270326032907195807580328091769076728570857283918381326132803270326032907190317580328093657283506386539582538291726052653280327032603232802130659892867285728375638653538290626052653280326032328092857683508286328032) = box12112_2_gram107_run128 :=
  run_from_eq row12112Orientation.signs 32 101 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163806250628491907160314031958043106598439861977695936590658193978372839183865353827632653281327132613280327032603290714031958032806130213065984398609872859365906572836532803270326032907195807580328091769076728570857283918381326132803270326032907190317580328093657283506386539582538291726052653280327032603232802130659892867285728375638653538290626052653280326032328092857683508286328032 box12112_2_gram107_run0_eq (run_from_eq row12112Orientation.signs 32 69 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b2769176769592857285936592837283718376326532613264814381849095807580213032108196906521638062506284919071603140319580431065984398619776959365906581939783728391838653538276326532813271326132803270326032907140319580328061302130659843986098728593659065728365328032703260329071958075803280917690767285708572839183813261328032703260329071903175803280 box12112_2_gram107_run32_eq (run_from_eq row12112Orientation.signs 32 37 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b27691767695928572859365928372837183763265326132648143818490958075802130321081969065216380625062849190716031403195804310659843986197769593659065819397837283918386535382763265328132713261328032703260329071403195803280 box12112_2_gram107_run64_eq (run_from_eq row12112Orientation.signs 32 5 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163 box12112_2_gram107_run96_eq (box12112_2_gram107_run128_eq))))

def box12112_2_gram107 : Tree 12 := .close 133 0xb4a5b5a4b56354635382b342b4326432436164314231439861974296b376b276917676959285728593659283728371837632653261326481438184909580758021303210819690652163806250628491907160314031958043106598439861977695936590658193978372839183865353827632653281327132613280327032603290714031958032806130213065984398609872859365906572836532803270326032907195807580328091769076728570857283918381326132803270326032907190317580328093657283506386539582538291726052653280327032603232802130659892867285728375638653538290626052653280326032328092857683508286328032
private theorem box12112_2_gram107_checked : box12112_2_gram107.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram106_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram107_run (by decide +kernel)

private theorem box12112_2_gram108_run : box12112_2_gram106_right.bind (run row12112Orientation.signs 0 0x0) = box12112_2_gram106_right :=
  run_from_zero row12112Orientation.signs 0 box12112_2_gram106_right

private def box12112_2_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram106_right 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram108_left : Option (Grid 12) := box12112_2_gram108_leftRows.map Grid.ofRows
private theorem box12112_2_gram108_left_eq : splitChild? row12112Orientation.signs box12112_2_gram106_right 0 0 2 3 (30344089542951) false = box12112_2_gram108_left := by decide +kernel

private def box12112_2_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram106_right 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram108_right : Option (Grid 12) := box12112_2_gram108_rightRows.map Grid.ofRows
private theorem box12112_2_gram108_right_eq : splitChild? row12112Orientation.signs box12112_2_gram106_right 0 0 2 3 (30344089542951) true = box12112_2_gram108_right := by decide +kernel

private def box12112_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram108_left.bind (run row12112Orientation.signs 16 0x7285753272857532728575325132421072857283756351628632653261322130))).map Grid.toRows)
private def box12112_2_gram109_run0 : Option (Grid 12) := box12112_2_gram109_run0Rows.map Grid.ofRows
private theorem box12112_2_gram109_run0_eq : (box12112_2_gram108_left.bind (run row12112Orientation.signs 16 0x7285753272857532728575325132421072857283756351628632653261322130)) = box12112_2_gram109_run0 := by decide +kernel

private theorem box12112_2_gram109_run : box12112_2_gram108_left.bind (run row12112Orientation.signs 16 0x7285753272857532728575325132421072857283756351628632653261322130) = box12112_2_gram109_run0 :=
  box12112_2_gram109_run0_eq

private def box12112_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram109_run0 0 0 3 6 (-26132656246120) false).map Grid.toRows)
private def box12112_2_gram109_left : Option (Grid 12) := box12112_2_gram109_leftRows.map Grid.ofRows
private theorem box12112_2_gram109_left_eq : splitChild? row12112Orientation.signs box12112_2_gram109_run0 0 0 3 6 (-26132656246120) false = box12112_2_gram109_left := by decide +kernel

private def box12112_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram109_run0 0 0 3 6 (-26132656246120) true).map Grid.toRows)
private def box12112_2_gram109_right : Option (Grid 12) := box12112_2_gram109_rightRows.map Grid.ofRows
private theorem box12112_2_gram109_right_eq : splitChild? row12112Orientation.signs box12112_2_gram109_run0 0 0 3 6 (-26132656246120) true = box12112_2_gram109_right := by decide +kernel

private def box12112_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram109_left.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_2_gram110_run0 : Option (Grid 12) := box12112_2_gram110_run0Rows.map Grid.ofRows
private theorem box12112_2_gram110_run0_eq : (box12112_2_gram109_left.bind (run row12112Orientation.signs 1 0x6532)) = box12112_2_gram110_run0 := by decide +kernel

private theorem box12112_2_gram110_run : box12112_2_gram109_left.bind (run row12112Orientation.signs 1 0x6532) = box12112_2_gram110_run0 :=
  box12112_2_gram110_run0_eq

private def box12112_2_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram110_run0 0 0 2 8 (-168780542729674) false).map Grid.toRows)
private def box12112_2_gram110_left : Option (Grid 12) := box12112_2_gram110_leftRows.map Grid.ofRows
private theorem box12112_2_gram110_left_eq : splitChild? row12112Orientation.signs box12112_2_gram110_run0 0 0 2 8 (-168780542729674) false = box12112_2_gram110_left := by decide +kernel

private def box12112_2_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram110_run0 0 0 2 8 (-168780542729674) true).map Grid.toRows)
private def box12112_2_gram110_right : Option (Grid 12) := box12112_2_gram110_rightRows.map Grid.ofRows
private theorem box12112_2_gram110_right_eq : splitChild? row12112Orientation.signs box12112_2_gram110_run0 0 0 2 8 (-168780542729674) true = box12112_2_gram110_right := by decide +kernel

private def box12112_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram110_left.bind (run row12112Orientation.signs 26 0x72859783753271329176769572859365958275327132927191767285978393659582917275327132927192867683728386528632))).map Grid.toRows)
private def box12112_2_gram111_run0 : Option (Grid 12) := box12112_2_gram111_run0Rows.map Grid.ofRows
private theorem box12112_2_gram111_run0_eq : (box12112_2_gram110_left.bind (run row12112Orientation.signs 26 0x72859783753271329176769572859365958275327132927191767285978393659582917275327132927192867683728386528632)) = box12112_2_gram111_run0 := by decide +kernel

private theorem box12112_2_gram111_run : box12112_2_gram110_left.bind (run row12112Orientation.signs 26 0x72859783753271329176769572859365958275327132927191767285978393659582917275327132927192867683728386528632) = box12112_2_gram111_run0 :=
  box12112_2_gram111_run0_eq

private def box12112_2_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram111_run0 0 0 2 3 (22512411886295) false).map Grid.toRows)
private def box12112_2_gram111_left : Option (Grid 12) := box12112_2_gram111_leftRows.map Grid.ofRows
private theorem box12112_2_gram111_left_eq : splitChild? row12112Orientation.signs box12112_2_gram111_run0 0 0 2 3 (22512411886295) false = box12112_2_gram111_left := by decide +kernel

private def box12112_2_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram111_run0 0 0 2 3 (22512411886295) true).map Grid.toRows)
private def box12112_2_gram111_right : Option (Grid 12) := box12112_2_gram111_rightRows.map Grid.ofRows
private theorem box12112_2_gram111_right_eq : splitChild? row12112Orientation.signs box12112_2_gram111_run0 0 0 2 3 (22512411886295) true = box12112_2_gram111_right := by decide +kernel

private def box12112_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram111_left.bind (run row12112Orientation.signs 25 0x3120329692868693216393629271619792869176728586939783768372839362865286327632753265327132613292712130))).map Grid.toRows)
private def box12112_2_gram112_run0 : Option (Grid 12) := box12112_2_gram112_run0Rows.map Grid.ofRows
private theorem box12112_2_gram112_run0_eq : (box12112_2_gram111_left.bind (run row12112Orientation.signs 25 0x3120329692868693216393629271619792869176728586939783768372839362865286327632753265327132613292712130)) = box12112_2_gram112_run0 := by decide +kernel

private theorem box12112_2_gram112_run : box12112_2_gram111_left.bind (run row12112Orientation.signs 25 0x3120329692868693216393629271619792869176728586939783768372839362865286327632753265327132613292712130) = box12112_2_gram112_run0 :=
  box12112_2_gram112_run0_eq

def box12112_2_gram112 : Tree 12 := .close 25 0x3120329692868693216393629271619792869176728586939783768372839362865286327632753265327132613292712130
private theorem box12112_2_gram112_checked : box12112_2_gram112.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram111_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram112_run (by decide +kernel)

private def box12112_2_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130))).map Grid.toRows)
private def box12112_2_gram113_run0 : Option (Grid 12) := box12112_2_gram113_run0Rows.map Grid.ofRows
private theorem box12112_2_gram113_run0_eq : (box12112_2_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130)) = box12112_2_gram113_run0 := by decide +kernel

private theorem box12112_2_gram113_run : box12112_2_gram111_right.bind (run row12112Orientation.signs 6 0x928692638692863292712130) = box12112_2_gram113_run0 :=
  box12112_2_gram113_run0_eq

def box12112_2_gram113 : Tree 12 := .close 6 0x928692638692863292712130
private theorem box12112_2_gram113_checked : box12112_2_gram113.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram111_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram113_run (by decide +kernel)

def box12112_2_gram111 : Tree 12 := .split 26 0x72859783753271329176769572859365958275327132927191767285978393659582917275327132927192867683728386528632 2 3 (22512411886295) box12112_2_gram112 box12112_2_gram113
private theorem box12112_2_gram111_checked : box12112_2_gram111.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram110_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram111_run box12112_2_gram111_left_eq box12112_2_gram111_right_eq box12112_2_gram112_checked box12112_2_gram113_checked

private def box12112_2_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652))).map Grid.toRows)
private def box12112_2_gram114_run0 : Option (Grid 12) := box12112_2_gram114_run0Rows.map Grid.ofRows
private theorem box12112_2_gram114_run0_eq : (box12112_2_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652)) = box12112_2_gram114_run0 := by decide +kernel

private theorem box12112_2_gram114_run : box12112_2_gram110_right.bind (run row12112Orientation.signs 2 0xa2858652) = box12112_2_gram114_run0 :=
  box12112_2_gram114_run0_eq

private def box12112_2_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram114_run0 0 0 2 3 (22512411886295) false).map Grid.toRows)
private def box12112_2_gram114_left : Option (Grid 12) := box12112_2_gram114_leftRows.map Grid.ofRows
private theorem box12112_2_gram114_left_eq : splitChild? row12112Orientation.signs box12112_2_gram114_run0 0 0 2 3 (22512411886295) false = box12112_2_gram114_left := by decide +kernel

private def box12112_2_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram114_run0 0 0 2 3 (22512411886295) true).map Grid.toRows)
private def box12112_2_gram114_right : Option (Grid 12) := box12112_2_gram114_rightRows.map Grid.ofRows
private theorem box12112_2_gram114_right_eq : splitChild? row12112Orientation.signs box12112_2_gram114_run0 0 0 2 3 (22512411886295) true = box12112_2_gram114_right := by decide +kernel

private def box12112_2_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram114_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b5635163b372b172a172917276326532713251329286b276b16576837283863261322130))).map Grid.toRows)
private def box12112_2_gram115_run0 : Option (Grid 12) := box12112_2_gram115_run0Rows.map Grid.ofRows
private theorem box12112_2_gram115_run0_eq : (box12112_2_gram114_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b5635163b372b172a172917276326532713251329286b276b16576837283863261322130)) = box12112_2_gram115_run0 := by decide +kernel

private theorem box12112_2_gram115_run : box12112_2_gram114_left.bind (run row12112Orientation.signs 21 0x61b7b1a5a194b5635163b372b172a172917276326532713251329286b276b16576837283863261322130) = box12112_2_gram115_run0 :=
  box12112_2_gram115_run0_eq

def box12112_2_gram115 : Tree 12 := .close 21 0x61b7b1a5a194b5635163b372b172a172917276326532713251329286b276b16576837283863261322130
private theorem box12112_2_gram115_checked : box12112_2_gram115.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram114_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram115_run (by decide +kernel)

private def box12112_2_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130))).map Grid.toRows)
private def box12112_2_gram116_run0 : Option (Grid 12) := box12112_2_gram116_run0Rows.map Grid.ofRows
private theorem box12112_2_gram116_run0_eq : (box12112_2_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130)) = box12112_2_gram116_run0 := by decide +kernel

private theorem box12112_2_gram116_run : box12112_2_gram114_right.bind (run row12112Orientation.signs 7 0x8296928692639362863292712130) = box12112_2_gram116_run0 :=
  box12112_2_gram116_run0_eq

def box12112_2_gram116 : Tree 12 := .close 7 0x8296928692639362863292712130
private theorem box12112_2_gram116_checked : box12112_2_gram116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram114_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram116_run (by decide +kernel)

def box12112_2_gram114 : Tree 12 := .split 2 0xa2858652 2 3 (22512411886295) box12112_2_gram115 box12112_2_gram116
private theorem box12112_2_gram114_checked : box12112_2_gram114.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram110_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram114_run box12112_2_gram114_left_eq box12112_2_gram114_right_eq box12112_2_gram115_checked box12112_2_gram116_checked

def box12112_2_gram110 : Tree 12 := .split 1 0x6532 2 8 (-168780542729674) box12112_2_gram111 box12112_2_gram114
private theorem box12112_2_gram110_checked : box12112_2_gram110.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram109_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram110_run box12112_2_gram110_left_eq box12112_2_gram110_right_eq box12112_2_gram111_checked box12112_2_gram114_checked

private def box12112_2_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram109_right.bind (run row12112Orientation.signs 5 0x51635063763265326132))).map Grid.toRows)
private def box12112_2_gram117_run0 : Option (Grid 12) := box12112_2_gram117_run0Rows.map Grid.ofRows
private theorem box12112_2_gram117_run0_eq : (box12112_2_gram109_right.bind (run row12112Orientation.signs 5 0x51635063763265326132)) = box12112_2_gram117_run0 := by decide +kernel

private theorem box12112_2_gram117_run : box12112_2_gram109_right.bind (run row12112Orientation.signs 5 0x51635063763265326132) = box12112_2_gram117_run0 :=
  box12112_2_gram117_run0_eq

private def box12112_2_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram117_run0 0 0 2 8 (-168780542729674) false).map Grid.toRows)
private def box12112_2_gram117_left : Option (Grid 12) := box12112_2_gram117_leftRows.map Grid.ofRows
private theorem box12112_2_gram117_left_eq : splitChild? row12112Orientation.signs box12112_2_gram117_run0 0 0 2 8 (-168780542729674) false = box12112_2_gram117_left := by decide +kernel

private def box12112_2_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram117_run0 0 0 2 8 (-168780542729674) true).map Grid.toRows)
private def box12112_2_gram117_right : Option (Grid 12) := box12112_2_gram117_rightRows.map Grid.ofRows
private theorem box12112_2_gram117_right_eq : splitChild? row12112Orientation.signs box12112_2_gram117_run0 0 0 2 8 (-168780542729674) true = box12112_2_gram117_right := by decide +kernel

private def box12112_2_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram117_left.bind (run row12112Orientation.signs 32 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563b263b372b263b372b263b163b372b263b3727132b263b372b263b37272859365b2639582b37275327285b263753292719286b376768372838163508286528632))).map Grid.toRows)
private def box12112_2_gram118_run0 : Option (Grid 12) := box12112_2_gram118_run0Rows.map Grid.ofRows
private theorem box12112_2_gram118_run0_eq : (box12112_2_gram117_left.bind (run row12112Orientation.signs 32 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563b263b372b263b372b263b163b372b263b3727132b263b372b263b37272859365b2639582b37275327285b263753292719286b376768372838163508286528632)) = box12112_2_gram118_run0 := by decide +kernel

private def box12112_2_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram118_run0.bind (run row12112Orientation.signs 29 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563))).map Grid.toRows)
private def box12112_2_gram118_run32 : Option (Grid 12) := box12112_2_gram118_run32Rows.map Grid.ofRows
private theorem box12112_2_gram118_run32_eq : (box12112_2_gram118_run0.bind (run row12112Orientation.signs 29 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563)) = box12112_2_gram118_run32 := by decide +kernel

private theorem box12112_2_gram118_run : box12112_2_gram117_left.bind (run row12112Orientation.signs 61 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563b263b372b263b372b263b163b372b263b3727132b263b372b263b37272859365b2639582b37275327285b263753292719286b376768372838163508286528632) = box12112_2_gram118_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563b263b372b263b372b263b163b372b263b3727132b263b372b263b37272859365b2639582b37275327285b263753292719286b376768372838163508286528632 box12112_2_gram118_run0_eq (box12112_2_gram118_run32_eq)

private def box12112_2_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram118_run32 0 0 2 3 (22512411886295) false).map Grid.toRows)
private def box12112_2_gram118_left : Option (Grid 12) := box12112_2_gram118_leftRows.map Grid.ofRows
private theorem box12112_2_gram118_left_eq : splitChild? row12112Orientation.signs box12112_2_gram118_run32 0 0 2 3 (22512411886295) false = box12112_2_gram118_left := by decide +kernel

private def box12112_2_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram118_run32 0 0 2 3 (22512411886295) true).map Grid.toRows)
private def box12112_2_gram118_right : Option (Grid 12) := box12112_2_gram118_rightRows.map Grid.ofRows
private theorem box12112_2_gram118_right_eq : splitChild? row12112Orientation.signs box12112_2_gram118_run32 0 0 2 3 (22512411886295) true = box12112_2_gram118_right := by decide +kernel

private def box12112_2_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram118_left.bind (run row12112Orientation.signs 32 0x54325461436153416431432154ba51ba619791b642969286b1a5a1946194978376839183b56381635163645343b25382b972b372a1729362865286327632b5326532b432b1327132613251329271425121304310))).map Grid.toRows)
private def box12112_2_gram119_run0 : Option (Grid 12) := box12112_2_gram119_run0Rows.map Grid.ofRows
private theorem box12112_2_gram119_run0_eq : (box12112_2_gram118_left.bind (run row12112Orientation.signs 32 0x54325461436153416431432154ba51ba619791b642969286b1a5a1946194978376839183b56381635163645343b25382b972b372a1729362865286327632b5326532b432b1327132613251329271425121304310)) = box12112_2_gram119_run0 := by decide +kernel

private def box12112_2_gram119_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram119_run0.bind (run row12112Orientation.signs 10 0x54325461436153416431432154ba51ba619791b6))).map Grid.toRows)
private def box12112_2_gram119_run32 : Option (Grid 12) := box12112_2_gram119_run32Rows.map Grid.ofRows
private theorem box12112_2_gram119_run32_eq : (box12112_2_gram119_run0.bind (run row12112Orientation.signs 10 0x54325461436153416431432154ba51ba619791b6)) = box12112_2_gram119_run32 := by decide +kernel

private theorem box12112_2_gram119_run : box12112_2_gram118_left.bind (run row12112Orientation.signs 42 0x54325461436153416431432154ba51ba619791b642969286b1a5a1946194978376839183b56381635163645343b25382b972b372a1729362865286327632b5326532b432b1327132613251329271425121304310) = box12112_2_gram119_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x54325461436153416431432154ba51ba619791b642969286b1a5a1946194978376839183b56381635163645343b25382b972b372a1729362865286327632b5326532b432b1327132613251329271425121304310 box12112_2_gram119_run0_eq (box12112_2_gram119_run32_eq)

def box12112_2_gram119 : Tree 12 := .close 42 0x54325461436153416431432154ba51ba619791b642969286b1a5a1946194978376839183b56381635163645343b25382b972b372a1729362865286327632b5326532b432b1327132613251329271425121304310
private theorem box12112_2_gram119_checked : box12112_2_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram118_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram119_run (by decide +kernel)

private def box12112_2_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram118_right.bind (run row12112Orientation.signs 11 0xb1a4a1949183a172b432b13281327132425121304310))).map Grid.toRows)
private def box12112_2_gram120_run0 : Option (Grid 12) := box12112_2_gram120_run0Rows.map Grid.ofRows
private theorem box12112_2_gram120_run0_eq : (box12112_2_gram118_right.bind (run row12112Orientation.signs 11 0xb1a4a1949183a172b432b13281327132425121304310)) = box12112_2_gram120_run0 := by decide +kernel

private theorem box12112_2_gram120_run : box12112_2_gram118_right.bind (run row12112Orientation.signs 11 0xb1a4a1949183a172b432b13281327132425121304310) = box12112_2_gram120_run0 :=
  box12112_2_gram120_run0_eq

def box12112_2_gram120 : Tree 12 := .close 11 0xb1a4a1949183a172b432b13281327132425121304310
private theorem box12112_2_gram120_checked : box12112_2_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram118_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram120_run (by decide +kernel)

def box12112_2_gram118 : Tree 12 := .split 61 0x54baa28597839183b563b263b43242514051431054baa8b59365b372b832b43242514051431054bab563b2639582b3729271405154ba9183b563b263b372b263b372b263b163b372b263b3727132b263b372b263b37272859365b2639582b37275327285b263753292719286b376768372838163508286528632 2 3 (22512411886295) box12112_2_gram119 box12112_2_gram120
private theorem box12112_2_gram118_checked : box12112_2_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram118_run box12112_2_gram118_left_eq box12112_2_gram118_right_eq box12112_2_gram119_checked box12112_2_gram120_checked

private def box12112_2_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram117_right.bind (run row12112Orientation.signs 32 0xb1a4a154b463b453645343b24251431054bab432b1324031431043b24251403154bab26343b2b372b532425154bab563b263b372b263b372b263b163b372b263b372b263b372b263b376768372838652))).map Grid.toRows)
private def box12112_2_gram121_run0 : Option (Grid 12) := box12112_2_gram121_run0Rows.map Grid.ofRows
private theorem box12112_2_gram121_run0_eq : (box12112_2_gram117_right.bind (run row12112Orientation.signs 32 0xb1a4a154b463b453645343b24251431054bab432b1324031431043b24251403154bab26343b2b372b532425154bab563b263b372b263b372b263b163b372b263b372b263b372b263b376768372838652)) = box12112_2_gram121_run0 := by decide +kernel

private def box12112_2_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram121_run0.bind (run row12112Orientation.signs 8 0xb1a4a154b463b453645343b242514310))).map Grid.toRows)
private def box12112_2_gram121_run32 : Option (Grid 12) := box12112_2_gram121_run32Rows.map Grid.ofRows
private theorem box12112_2_gram121_run32_eq : (box12112_2_gram121_run0.bind (run row12112Orientation.signs 8 0xb1a4a154b463b453645343b242514310)) = box12112_2_gram121_run32 := by decide +kernel

private theorem box12112_2_gram121_run : box12112_2_gram117_right.bind (run row12112Orientation.signs 40 0xb1a4a154b463b453645343b24251431054bab432b1324031431043b24251403154bab26343b2b372b532425154bab563b263b372b263b372b263b163b372b263b372b263b372b263b376768372838652) = box12112_2_gram121_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb1a4a154b463b453645343b24251431054bab432b1324031431043b24251403154bab26343b2b372b532425154bab563b263b372b263b372b263b163b372b263b372b263b372b263b376768372838652 box12112_2_gram121_run0_eq (box12112_2_gram121_run32_eq)

def box12112_2_gram121 : Tree 12 := .close 40 0xb1a4a154b463b453645343b24251431054bab432b1324031431043b24251403154bab26343b2b372b532425154bab563b263b372b263b372b263b163b372b263b372b263b372b263b376768372838652
private theorem box12112_2_gram121_checked : box12112_2_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram117_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram121_run (by decide +kernel)

def box12112_2_gram117 : Tree 12 := .split 5 0x51635063763265326132 2 8 (-168780542729674) box12112_2_gram118 box12112_2_gram121
private theorem box12112_2_gram117_checked : box12112_2_gram117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram109_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram117_run box12112_2_gram117_left_eq box12112_2_gram117_right_eq box12112_2_gram118_checked box12112_2_gram121_checked

def box12112_2_gram109 : Tree 12 := .split 16 0x7285753272857532728575325132421072857283756351628632653261322130 3 6 (-26132656246120) box12112_2_gram110 box12112_2_gram117
private theorem box12112_2_gram109_checked : box12112_2_gram109.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram108_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram109_run box12112_2_gram109_left_eq box12112_2_gram109_right_eq box12112_2_gram110_checked box12112_2_gram117_checked

private def box12112_2_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram108_right.bind (run row12112Orientation.signs 32 0x80969062907160989065867395827132703292719071728580527532703250329031752172839183726350639362516286326532813261325132603292712130))).map Grid.toRows)
private def box12112_2_gram122_run0 : Option (Grid 12) := box12112_2_gram122_run0Rows.map Grid.ofRows
private theorem box12112_2_gram122_run0_eq : (box12112_2_gram108_right.bind (run row12112Orientation.signs 32 0x80969062907160989065867395827132703292719071728580527532703250329031752172839183726350639362516286326532813261325132603292712130)) = box12112_2_gram122_run0 := by decide +kernel

private theorem box12112_2_gram122_run : box12112_2_gram108_right.bind (run row12112Orientation.signs 32 0x80969062907160989065867395827132703292719071728580527532703250329031752172839183726350639362516286326532813261325132603292712130) = box12112_2_gram122_run0 :=
  box12112_2_gram122_run0_eq

def box12112_2_gram122 : Tree 12 := .close 32 0x80969062907160989065867395827132703292719071728580527532703250329031752172839183726350639362516286326532813261325132603292712130
private theorem box12112_2_gram122_checked : box12112_2_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram108_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram122_run (by decide +kernel)

def box12112_2_gram108 : Tree 12 := .split 0 0x0 2 3 (30344089542951) box12112_2_gram109 box12112_2_gram122
private theorem box12112_2_gram108_checked : box12112_2_gram108.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram106_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram108_run box12112_2_gram108_left_eq box12112_2_gram108_right_eq box12112_2_gram109_checked box12112_2_gram122_checked

def box12112_2_gram106 : Tree 12 := .split 2 0x76838632 2 8 (-180634374152753) box12112_2_gram107 box12112_2_gram108
private theorem box12112_2_gram106_checked : box12112_2_gram106.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram105_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram106_run box12112_2_gram106_left_eq box12112_2_gram106_right_eq box12112_2_gram107_checked box12112_2_gram108_checked

private def box12112_2_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram105_right.bind (run row12112Orientation.signs 7 0x7563768351638653516265326132))).map Grid.toRows)
private def box12112_2_gram123_run0 : Option (Grid 12) := box12112_2_gram123_run0Rows.map Grid.ofRows
private theorem box12112_2_gram123_run0_eq : (box12112_2_gram105_right.bind (run row12112Orientation.signs 7 0x7563768351638653516265326132)) = box12112_2_gram123_run0 := by decide +kernel

private theorem box12112_2_gram123_run : box12112_2_gram105_right.bind (run row12112Orientation.signs 7 0x7563768351638653516265326132) = box12112_2_gram123_run0 :=
  box12112_2_gram123_run0_eq

private def box12112_2_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram123_run0 0 0 2 8 (-180634374152753) false).map Grid.toRows)
private def box12112_2_gram123_left : Option (Grid 12) := box12112_2_gram123_leftRows.map Grid.ofRows
private theorem box12112_2_gram123_left_eq : splitChild? row12112Orientation.signs box12112_2_gram123_run0 0 0 2 8 (-180634374152753) false = box12112_2_gram123_left := by decide +kernel

private def box12112_2_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram123_run0 0 0 2 8 (-180634374152753) true).map Grid.toRows)
private def box12112_2_gram123_right : Option (Grid 12) := box12112_2_gram123_rightRows.map Grid.ofRows
private theorem box12112_2_gram123_right_eq : splitChild? row12112Orientation.signs box12112_2_gram123_run0 0 0 2 8 (-180634374152753) true = box12112_2_gram123_right := by decide +kernel

private def box12112_2_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram123_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b16572839183b5638653538280626052b832863265327032328072859365906572837563506386535382906280626052653281323280b387958676835082b83286328032))).map Grid.toRows)
private def box12112_2_gram124_run0 : Option (Grid 12) := box12112_2_gram124_run0Rows.map Grid.ofRows
private theorem box12112_2_gram124_run0_eq : (box12112_2_gram123_left.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b16572839183b5638653538280626052b832863265327032328072859365906572837563506386535382906280626052653281323280b387958676835082b83286328032)) = box12112_2_gram124_run0 := by decide +kernel

private def box12112_2_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram124_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b1657283))).map Grid.toRows)
private def box12112_2_gram124_run32 : Option (Grid 12) := box12112_2_gram124_run32Rows.map Grid.ofRows
private theorem box12112_2_gram124_run32_eq : (box12112_2_gram124_run0.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b1657283)) = box12112_2_gram124_run32 := by decide +kernel

private def box12112_2_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram124_run32.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b263506386538062))).map Grid.toRows)
private def box12112_2_gram124_run64 : Option (Grid 12) := box12112_2_gram124_run64Rows.map Grid.ofRows
private theorem box12112_2_gram124_run64_eq : (box12112_2_gram124_run32.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b263506386538062)) = box12112_2_gram124_run64 := by decide +kernel

private def box12112_2_gram124_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram124_run64.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875))).map Grid.toRows)
private def box12112_2_gram124_run96 : Option (Grid 12) := box12112_2_gram124_run96Rows.map Grid.ofRows
private theorem box12112_2_gram124_run96_eq : (box12112_2_gram124_run64.bind (run row12112Orientation.signs 32 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875)) = box12112_2_gram124_run96 := by decide +kernel

private def box12112_2_gram124_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram124_run96.bind (run row12112Orientation.signs 17 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a7213280))).map Grid.toRows)
private def box12112_2_gram124_run128 : Option (Grid 12) := box12112_2_gram124_run128Rows.map Grid.ofRows
private theorem box12112_2_gram124_run128_eq : (box12112_2_gram124_run96.bind (run row12112Orientation.signs 17 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a7213280)) = box12112_2_gram124_run128 := by decide +kernel

private theorem box12112_2_gram124_run : box12112_2_gram123_left.bind (run row12112Orientation.signs 145 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b16572839183b5638653538280626052b832863265327032328072859365906572837563506386535382906280626052653281323280b387958676835082b83286328032) = box12112_2_gram124_run128 :=
  run_from_eq row12112Orientation.signs 32 113 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b16572839183b5638653538280626052b832863265327032328072859365906572837563506386535382906280626052653281323280b387958676835082b83286328032 box12112_2_gram124_run0_eq (run_from_eq row12112Orientation.signs 32 81 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b1657283 box12112_2_gram124_run32_eq (run_from_eq row12112Orientation.signs 32 49 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b263506386538062 box12112_2_gram124_run64_eq (run_from_eq row12112Orientation.signs 32 17 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875 box12112_2_gram124_run96_eq (box12112_2_gram124_run128_eq))))

def box12112_2_gram124 : Tree 12 := .close 145 0x51baa1b7b1a5a1949183b56351635382b3726532b132813271326132a941a72132802130619753867695a2857285a875a1949783728391838273b2638653b372a172806286327632653281327132a721958075803280613021306098a2857285a875936590657283b2638653b372a1728062506286326532713270329071a7219580758032802130609853869086a2857285a875a19472839183b2635063865380628632653281327132703290717580328021306098b387538690869365728350638653a7b280626052b832653270326032907190313280b38795865386b16572839183b5638653538280626052b832863265327032328072859365906572837563506386535382906280626052653281323280b387958676835082b83286328032
private theorem box12112_2_gram124_checked : box12112_2_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram123_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram124_run (by decide +kernel)

private def box12112_2_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram123_right.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_2_gram125_run0 : Option (Grid 12) := box12112_2_gram125_run0Rows.map Grid.ofRows
private theorem box12112_2_gram125_run0_eq : (box12112_2_gram123_right.bind (run row12112Orientation.signs 1 0x7285)) = box12112_2_gram125_run0 := by decide +kernel

private theorem box12112_2_gram125_run : box12112_2_gram123_right.bind (run row12112Orientation.signs 1 0x7285) = box12112_2_gram125_run0 :=
  box12112_2_gram125_run0_eq

private def box12112_2_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram125_run0 0 0 2 3 (30344089542951) false).map Grid.toRows)
private def box12112_2_gram125_left : Option (Grid 12) := box12112_2_gram125_leftRows.map Grid.ofRows
private theorem box12112_2_gram125_left_eq : splitChild? row12112Orientation.signs box12112_2_gram125_run0 0 0 2 3 (30344089542951) false = box12112_2_gram125_left := by decide +kernel

private def box12112_2_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram125_run0 0 0 2 3 (30344089542951) true).map Grid.toRows)
private def box12112_2_gram125_right : Option (Grid 12) := box12112_2_gram125_rightRows.map Grid.ofRows
private theorem box12112_2_gram125_right_eq : splitChild? row12112Orientation.signs box12112_2_gram125_run0 0 0 2 3 (30344089542951) true = box12112_2_gram125_right := by decide +kernel

private def box12112_2_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram125_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3727285b263b37275327285b16575327285753242107283b26351322130))).map Grid.toRows)
private def box12112_2_gram126_run0 : Option (Grid 12) := box12112_2_gram126_run0Rows.map Grid.ofRows
private theorem box12112_2_gram126_run0_eq : (box12112_2_gram125_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3727285b263b37275327285b16575327285753242107283b26351322130)) = box12112_2_gram126_run0 := by decide +kernel

private theorem box12112_2_gram126_run : box12112_2_gram125_left.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b3727285b263b37275327285b16575327285753242107283b26351322130) = box12112_2_gram126_run0 :=
  box12112_2_gram126_run0_eq

private def box12112_2_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram126_run0 0 0 3 6 (-1872162220327) false).map Grid.toRows)
private def box12112_2_gram126_left : Option (Grid 12) := box12112_2_gram126_leftRows.map Grid.ofRows
private theorem box12112_2_gram126_left_eq : splitChild? row12112Orientation.signs box12112_2_gram126_run0 0 0 3 6 (-1872162220327) false = box12112_2_gram126_left := by decide +kernel

private def box12112_2_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram126_run0 0 0 3 6 (-1872162220327) true).map Grid.toRows)
private def box12112_2_gram126_right : Option (Grid 12) := box12112_2_gram126_rightRows.map Grid.ofRows
private theorem box12112_2_gram126_right_eq : splitChild? row12112Orientation.signs box12112_2_gram126_run0 0 0 3 6 (-1872162220327) true = box12112_2_gram126_right := by decide +kernel

private def box12112_2_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram126_left.bind (run row12112Orientation.signs 13 0x425154baa285a8b5b873b563b26351635063b372653261326032))).map Grid.toRows)
private def box12112_2_gram127_run0 : Option (Grid 12) := box12112_2_gram127_run0Rows.map Grid.ofRows
private theorem box12112_2_gram127_run0_eq : (box12112_2_gram126_left.bind (run row12112Orientation.signs 13 0x425154baa285a8b5b873b563b26351635063b372653261326032)) = box12112_2_gram127_run0 := by decide +kernel

private theorem box12112_2_gram127_run : box12112_2_gram126_left.bind (run row12112Orientation.signs 13 0x425154baa285a8b5b873b563b26351635063b372653261326032) = box12112_2_gram127_run0 :=
  box12112_2_gram127_run0_eq

private def box12112_2_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram127_run0 0 0 2 8 (-168780542729674) false).map Grid.toRows)
private def box12112_2_gram127_left : Option (Grid 12) := box12112_2_gram127_leftRows.map Grid.ofRows
private theorem box12112_2_gram127_left_eq : splitChild? row12112Orientation.signs box12112_2_gram127_run0 0 0 2 8 (-168780542729674) false = box12112_2_gram127_left := by decide +kernel

private def box12112_2_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_2_gram127_run0 0 0 2 8 (-168780542729674) true).map Grid.toRows)
private def box12112_2_gram127_right : Option (Grid 12) := box12112_2_gram127_rightRows.map Grid.ofRows
private theorem box12112_2_gram127_right_eq : splitChild? row12112Orientation.signs box12112_2_gram127_run0 0 0 2 8 (-168780542729674) true = box12112_2_gram127_right := by decide +kernel

private def box12112_2_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram127_left.bind (run row12112Orientation.signs 31 0x6341432143104296436561946453425343b292714251405154ba7285918393627532b4327132927143107285753271324051928672835082865286328132))).map Grid.toRows)
private def box12112_2_gram128_run0 : Option (Grid 12) := box12112_2_gram128_run0Rows.map Grid.ofRows
private theorem box12112_2_gram128_run0_eq : (box12112_2_gram127_left.bind (run row12112Orientation.signs 31 0x6341432143104296436561946453425343b292714251405154ba7285918393627532b4327132927143107285753271324051928672835082865286328132)) = box12112_2_gram128_run0 := by decide +kernel

private theorem box12112_2_gram128_run : box12112_2_gram127_left.bind (run row12112Orientation.signs 31 0x6341432143104296436561946453425343b292714251405154ba7285918393627532b4327132927143107285753271324051928672835082865286328132) = box12112_2_gram128_run0 :=
  box12112_2_gram128_run0_eq

def box12112_2_gram128 : Tree 12 := .close 31 0x6341432143104296436561946453425343b292714251405154ba7285918393627532b4327132927143107285753271324051928672835082865286328132
private theorem box12112_2_gram128_checked : box12112_2_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram127_left = true :=
  Tree.checkToFrom_close_eq box12112_2_gram128_run (by decide +kernel)

private def box12112_2_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram127_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b543b2a1724031a3b6a7b5b563b26343b2b3727283))).map Grid.toRows)
private def box12112_2_gram129_run0 : Option (Grid 12) := box12112_2_gram129_run0Rows.map Grid.ofRows
private theorem box12112_2_gram129_run0_eq : (box12112_2_gram127_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b543b2a1724031a3b6a7b5b563b26343b2b3727283)) = box12112_2_gram129_run0 := by decide +kernel

private theorem box12112_2_gram129_run : box12112_2_gram127_right.bind (run row12112Orientation.signs 17 0xb1a4b432b132a132a3414310a3b543b2a1724031a3b6a7b5b563b26343b2b3727283) = box12112_2_gram129_run0 :=
  box12112_2_gram129_run0_eq

def box12112_2_gram129 : Tree 12 := .close 17 0xb1a4b432b132a132a3414310a3b543b2a1724031a3b6a7b5b563b26343b2b3727283
private theorem box12112_2_gram129_checked : box12112_2_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram127_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram129_run (by decide +kernel)

def box12112_2_gram127 : Tree 12 := .split 13 0x425154baa285a8b5b873b563b26351635063b372653261326032 2 8 (-168780542729674) box12112_2_gram128 box12112_2_gram129
private theorem box12112_2_gram127_checked : box12112_2_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram126_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram127_run box12112_2_gram127_left_eq box12112_2_gram127_right_eq box12112_2_gram128_checked box12112_2_gram129_checked

private def box12112_2_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram126_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b5b56343b2b372a1724031a3b7a7b5a285b5637563b26343b2b372425154baa8b576b3b873b563b2635163b37265326132))).map Grid.toRows)
private def box12112_2_gram130_run0 : Option (Grid 12) := box12112_2_gram130_run0Rows.map Grid.ofRows
private theorem box12112_2_gram130_run0_eq : (box12112_2_gram126_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b5b56343b2b372a1724031a3b7a7b5a285b5637563b26343b2b372425154baa8b576b3b873b563b2635163b37265326132)) = box12112_2_gram130_run0 := by decide +kernel

private theorem box12112_2_gram130_run : box12112_2_gram126_right.bind (run row12112Orientation.signs 31 0xb1a4b432b132a132a3414310a3b5b56343b2b372a1724031a3b7a7b5a285b5637563b26343b2b372425154baa8b576b3b873b563b2635163b37265326132) = box12112_2_gram130_run0 :=
  box12112_2_gram130_run0_eq

def box12112_2_gram130 : Tree 12 := .close 31 0xb1a4b432b132a132a3414310a3b5b56343b2b372a1724031a3b7a7b5a285b5637563b26343b2b372425154baa8b576b3b873b563b2635163b37265326132
private theorem box12112_2_gram130_checked : box12112_2_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram126_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram130_run (by decide +kernel)

def box12112_2_gram126 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b3727285b263b37275327285b16575327285753242107283b26351322130 3 6 (-1872162220327) box12112_2_gram127 box12112_2_gram130
private theorem box12112_2_gram126_checked : box12112_2_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram125_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram126_run box12112_2_gram126_left_eq box12112_2_gram126_right_eq box12112_2_gram127_checked box12112_2_gram130_checked

private def box12112_2_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram125_right.bind (run row12112Orientation.signs 32 0x6194648186908490648090866194907186906480703290714031726380527032503276918491439172839183718350639362906281528632813261325132603292712130))).map Grid.toRows)
private def box12112_2_gram131_run0 : Option (Grid 12) := box12112_2_gram131_run0Rows.map Grid.ofRows
private theorem box12112_2_gram131_run0_eq : (box12112_2_gram125_right.bind (run row12112Orientation.signs 32 0x6194648186908490648090866194907186906480703290714031726380527032503276918491439172839183718350639362906281528632813261325132603292712130)) = box12112_2_gram131_run0 := by decide +kernel

private def box12112_2_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram131_run0.bind (run row12112Orientation.signs 2 0x61946481))).map Grid.toRows)
private def box12112_2_gram131_run32 : Option (Grid 12) := box12112_2_gram131_run32Rows.map Grid.ofRows
private theorem box12112_2_gram131_run32_eq : (box12112_2_gram131_run0.bind (run row12112Orientation.signs 2 0x61946481)) = box12112_2_gram131_run32 := by decide +kernel

private theorem box12112_2_gram131_run : box12112_2_gram125_right.bind (run row12112Orientation.signs 34 0x6194648186908490648090866194907186906480703290714031726380527032503276918491439172839183718350639362906281528632813261325132603292712130) = box12112_2_gram131_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x6194648186908490648090866194907186906480703290714031726380527032503276918491439172839183718350639362906281528632813261325132603292712130 box12112_2_gram131_run0_eq (box12112_2_gram131_run32_eq)

def box12112_2_gram131 : Tree 12 := .close 34 0x6194648186908490648090866194907186906480703290714031726380527032503276918491439172839183718350639362906281528632813261325132603292712130
private theorem box12112_2_gram131_checked : box12112_2_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram125_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram131_run (by decide +kernel)

def box12112_2_gram125 : Tree 12 := .split 1 0x7285 2 3 (30344089542951) box12112_2_gram126 box12112_2_gram131
private theorem box12112_2_gram125_checked : box12112_2_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram123_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram125_run box12112_2_gram125_left_eq box12112_2_gram125_right_eq box12112_2_gram126_checked box12112_2_gram131_checked

def box12112_2_gram123 : Tree 12 := .split 7 0x7563768351638653516265326132 2 8 (-180634374152753) box12112_2_gram124 box12112_2_gram125
private theorem box12112_2_gram123_checked : box12112_2_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram105_right = true :=
  Tree.checkToFrom_split_eq box12112_2_gram123_run box12112_2_gram123_left_eq box12112_2_gram123_right_eq box12112_2_gram124_checked box12112_2_gram125_checked

def box12112_2_gram105 : Tree 12 := .split 2 0x86322130 3 6 (-14002409233223) box12112_2_gram106 box12112_2_gram123
private theorem box12112_2_gram105_checked : box12112_2_gram105.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram104_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram105_run box12112_2_gram105_left_eq box12112_2_gram105_right_eq box12112_2_gram106_checked box12112_2_gram123_checked

private def box12112_2_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_2_gram104_right.bind (run row12112Orientation.signs 6 0x803282968632927172302130))).map Grid.toRows)
private def box12112_2_gram132_run0 : Option (Grid 12) := box12112_2_gram132_run0Rows.map Grid.ofRows
private theorem box12112_2_gram132_run0_eq : (box12112_2_gram104_right.bind (run row12112Orientation.signs 6 0x803282968632927172302130)) = box12112_2_gram132_run0 := by decide +kernel

private theorem box12112_2_gram132_run : box12112_2_gram104_right.bind (run row12112Orientation.signs 6 0x803282968632927172302130) = box12112_2_gram132_run0 :=
  box12112_2_gram132_run0_eq

def box12112_2_gram132 : Tree 12 := .close 6 0x803282968632927172302130
private theorem box12112_2_gram132_checked : box12112_2_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram104_right = true :=
  Tree.checkToFrom_close_eq box12112_2_gram132_run (by decide +kernel)

def box12112_2_gram104 : Tree 12 := .split 1 0x7283 2 3 (46007444856263) box12112_2_gram105 box12112_2_gram132
theorem box12112_2_gram104_checked : box12112_2_gram104.checkToFrom row12112Orientation.signs (fun _ => false) box12112_2_gram103_left = true :=
  Tree.checkToFrom_split_eq box12112_2_gram104_run box12112_2_gram104_left_eq box12112_2_gram104_right_eq box12112_2_gram105_checked box12112_2_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
