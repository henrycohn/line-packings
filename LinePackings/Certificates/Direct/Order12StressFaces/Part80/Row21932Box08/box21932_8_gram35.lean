module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box08.Bounds

/-! # Gram checks for row 21932 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram15_right.bind (run row21932Orientation.signs 23 0x73215021713280327032827132107532813282718231732121303210813282718231213032102130321021303210))).map Grid.toRows)
private def box21932_8_gram35_run0 : Option (Grid 12) := box21932_8_gram35_run0Rows.map Grid.ofRows
private theorem box21932_8_gram35_run0_eq : (box21932_8_gram15_right.bind (run row21932Orientation.signs 23 0x73215021713280327032827132107532813282718231732121303210813282718231213032102130321021303210)) = box21932_8_gram35_run0 := by decide +kernel

private theorem box21932_8_gram35_run : box21932_8_gram15_right.bind (run row21932Orientation.signs 23 0x73215021713280327032827132107532813282718231732121303210813282718231213032102130321021303210) = box21932_8_gram35_run0 :=
  box21932_8_gram35_run0_eq

private def box21932_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram35_run0 0 0 2 4 (-85448375593677) false).map Grid.toRows)
private def box21932_8_gram35_left : Option (Grid 12) := box21932_8_gram35_leftRows.map Grid.ofRows
private theorem box21932_8_gram35_left_eq : splitChild? row21932Orientation.signs box21932_8_gram35_run0 0 0 2 4 (-85448375593677) false = box21932_8_gram35_left := by decide +kernel

private def box21932_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram35_run0 0 0 2 4 (-85448375593677) true).map Grid.toRows)
private def box21932_8_gram35_right : Option (Grid 12) := box21932_8_gram35_rightRows.map Grid.ofRows
private theorem box21932_8_gram35_right_eq : splitChild? row21932Orientation.signs box21932_8_gram35_run0 0 0 2 4 (-85448375593677) true = box21932_8_gram35_right := by decide +kernel

private def box21932_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram35_left.bind (run row21932Orientation.signs 4 0xa274a74343724321))).map Grid.toRows)
private def box21932_8_gram36_run0 : Option (Grid 12) := box21932_8_gram36_run0Rows.map Grid.ofRows
private theorem box21932_8_gram36_run0_eq : (box21932_8_gram35_left.bind (run row21932Orientation.signs 4 0xa274a74343724321)) = box21932_8_gram36_run0 := by decide +kernel

private theorem box21932_8_gram36_run : box21932_8_gram35_left.bind (run row21932Orientation.signs 4 0xa274a74343724321) = box21932_8_gram36_run0 :=
  box21932_8_gram36_run0_eq

private def box21932_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram36_run0 0 0 2 4 (-95984599126275) false).map Grid.toRows)
private def box21932_8_gram36_left : Option (Grid 12) := box21932_8_gram36_leftRows.map Grid.ofRows
private theorem box21932_8_gram36_left_eq : splitChild? row21932Orientation.signs box21932_8_gram36_run0 0 0 2 4 (-95984599126275) false = box21932_8_gram36_left := by decide +kernel

private def box21932_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram36_run0 0 0 2 4 (-95984599126275) true).map Grid.toRows)
private def box21932_8_gram36_right : Option (Grid 12) := box21932_8_gram36_rightRows.map Grid.ofRows
private theorem box21932_8_gram36_right_eq : splitChild? row21932Orientation.signs box21932_8_gram36_run0 0 0 2 4 (-95984599126275) true = box21932_8_gram36_right := by decide +kernel

private def box21932_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram36_left.bind (run row21932Orientation.signs 32 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321))).map Grid.toRows)
private def box21932_8_gram37_run0 : Option (Grid 12) := box21932_8_gram37_run0Rows.map Grid.ofRows
private theorem box21932_8_gram37_run0_eq : (box21932_8_gram36_left.bind (run row21932Orientation.signs 32 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321)) = box21932_8_gram37_run0 := by decide +kernel

private def box21932_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram37_run0.bind (run row21932Orientation.signs 32 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342))).map Grid.toRows)
private def box21932_8_gram37_run32 : Option (Grid 12) := box21932_8_gram37_run32Rows.map Grid.ofRows
private theorem box21932_8_gram37_run32_eq : (box21932_8_gram37_run0.bind (run row21932Orientation.signs 32 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342)) = box21932_8_gram37_run32 := by decide +kernel

private def box21932_8_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram37_run32.bind (run row21932Orientation.signs 17 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095ba))).map Grid.toRows)
private def box21932_8_gram37_run64 : Option (Grid 12) := box21932_8_gram37_run64Rows.map Grid.ofRows
private theorem box21932_8_gram37_run64_eq : (box21932_8_gram37_run32.bind (run row21932Orientation.signs 17 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095ba)) = box21932_8_gram37_run64 := by decide +kernel

private theorem box21932_8_gram37_run : box21932_8_gram36_left.bind (run row21932Orientation.signs 81 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321) = box21932_8_gram37_run64 :=
  run_from_eq row21932Orientation.signs 32 49 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321 box21932_8_gram37_run0_eq (run_from_eq row21932Orientation.signs 32 17 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342 box21932_8_gram37_run32_eq (box21932_8_gram37_run64_eq))

def box21932_8_gram37 : Tree 12 := .close 81 0xa396a9b595739762a53253719760921095baa5b9a9b5a3427042a5324031a96095baa5b9a086a9b571a4a674a274869395739163a24343a29762a732a532a132987153716190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321
private theorem box21932_8_gram37_checked : box21932_8_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram37_run (by decide +kernel)

private def box21932_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram36_right.bind (run row21932Orientation.signs 8 0xa274976460727642a042704254324031))).map Grid.toRows)
private def box21932_8_gram38_run0 : Option (Grid 12) := box21932_8_gram38_run0Rows.map Grid.ofRows
private theorem box21932_8_gram38_run0_eq : (box21932_8_gram36_right.bind (run row21932Orientation.signs 8 0xa274976460727642a042704254324031)) = box21932_8_gram38_run0 := by decide +kernel

private theorem box21932_8_gram38_run : box21932_8_gram36_right.bind (run row21932Orientation.signs 8 0xa274976460727642a042704254324031) = box21932_8_gram38_run0 :=
  box21932_8_gram38_run0_eq

private def box21932_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram38_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21932_8_gram38_left : Option (Grid 12) := box21932_8_gram38_leftRows.map Grid.ofRows
private theorem box21932_8_gram38_left_eq : splitChild? row21932Orientation.signs box21932_8_gram38_run0 0 0 1 2 (92919088964973) false = box21932_8_gram38_left := by decide +kernel

private def box21932_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram38_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21932_8_gram38_right : Option (Grid 12) := box21932_8_gram38_rightRows.map Grid.ofRows
private theorem box21932_8_gram38_right_eq : splitChild? row21932Orientation.signs box21932_8_gram38_run0 0 0 1 2 (92919088964973) true = box21932_8_gram38_right := by decide +kernel

private def box21932_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram38_left.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274716486939163954365729762a3426142a7327532813282719460a274a743a2439243637261726542a34273427142813282314031542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram39_run0 : Option (Grid 12) := box21932_8_gram39_run0Rows.map Grid.ofRows
private theorem box21932_8_gram39_run0_eq : (box21932_8_gram38_left.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274716486939163954365729762a3426142a7327532813282719460a274a743a2439243637261726542a34273427142813282314031542173215321432150213210)) = box21932_8_gram39_run0 := by decide +kernel

private def box21932_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram39_run0.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274))).map Grid.toRows)
private def box21932_8_gram39_run32 : Option (Grid 12) := box21932_8_gram39_run32Rows.map Grid.ofRows
private theorem box21932_8_gram39_run32_eq : (box21932_8_gram39_run0.bind (run row21932Orientation.signs 32 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274)) = box21932_8_gram39_run32 := by decide +kernel

private def box21932_8_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram39_run32.bind (run row21932Orientation.signs 30 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a960))).map Grid.toRows)
private def box21932_8_gram39_run64 : Option (Grid 12) := box21932_8_gram39_run64Rows.map Grid.ofRows
private theorem box21932_8_gram39_run64_eq : (box21932_8_gram39_run32.bind (run row21932Orientation.signs 30 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a960)) = box21932_8_gram39_run64 := by decide +kernel

private theorem box21932_8_gram39_run : box21932_8_gram38_left.bind (run row21932Orientation.signs 94 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274716486939163954365729762a3426142a7327532813282719460a274a743a2439243637261726542a34273427142813282314031542173215321432150213210) = box21932_8_gram39_run64 :=
  run_from_eq row21932Orientation.signs 32 62 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274716486939163954365729762a3426142a7327532813282719460a274a743a2439243637261726542a34273427142813282314031542173215321432150213210 box21932_8_gram39_run0_eq (run_from_eq row21932Orientation.signs 32 30 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274 box21932_8_gram39_run32_eq (box21932_8_gram39_run64_eq))

def box21932_8_gram39 : Tree 12 := .close 94 0x6593659095baa5b9a9b5a532a96095baa5b9a9b5a274a05495baa5b9a9b5a96095baa5b9a086a9b58671a96095baa5b9a086a9b5a674a732a532a96095baa5b9a086a9b5a674a2748693a342a042a732a53281328032987186718271a960a086a674a2748693a342a042a7328132803298718671957182719761a274716486939163954365729762a3426142a7327532813282719460a274a743a2439243637261726542a34273427142813282314031542173215321432150213210
private theorem box21932_8_gram39_checked : box21932_8_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram38_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram39_run (by decide +kernel)

private def box21932_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram38_right.bind (run row21932Orientation.signs 28 0x95baa5b9a9b59573a5327532976173215321a96021303210a674a2749163a743a243a04363726172a3427142614273214321402121303210))).map Grid.toRows)
private def box21932_8_gram40_run0 : Option (Grid 12) := box21932_8_gram40_run0Rows.map Grid.ofRows
private theorem box21932_8_gram40_run0_eq : (box21932_8_gram38_right.bind (run row21932Orientation.signs 28 0x95baa5b9a9b59573a5327532976173215321a96021303210a674a2749163a743a243a04363726172a3427142614273214321402121303210)) = box21932_8_gram40_run0 := by decide +kernel

private theorem box21932_8_gram40_run : box21932_8_gram38_right.bind (run row21932Orientation.signs 28 0x95baa5b9a9b59573a5327532976173215321a96021303210a674a2749163a743a243a04363726172a3427142614273214321402121303210) = box21932_8_gram40_run0 :=
  box21932_8_gram40_run0_eq

def box21932_8_gram40 : Tree 12 := .close 28 0x95baa5b9a9b59573a5327532976173215321a96021303210a674a2749163a743a243a04363726172a3427142614273214321402121303210
private theorem box21932_8_gram40_checked : box21932_8_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram40_run (by decide +kernel)

def box21932_8_gram38 : Tree 12 := .split 8 0xa274976460727642a042704254324031 1 2 (92919088964973) box21932_8_gram39 box21932_8_gram40
private theorem box21932_8_gram38_checked : box21932_8_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram38_run box21932_8_gram38_left_eq box21932_8_gram38_right_eq box21932_8_gram39_checked box21932_8_gram40_checked

def box21932_8_gram36 : Tree 12 := .split 4 0xa274a74343724321 2 4 (-95984599126275) box21932_8_gram37 box21932_8_gram38
private theorem box21932_8_gram36_checked : box21932_8_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram35_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram36_run box21932_8_gram36_left_eq box21932_8_gram36_right_eq box21932_8_gram37_checked box21932_8_gram38_checked

private def box21932_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram35_right.bind (run row21932Orientation.signs 2 0x54314321))).map Grid.toRows)
private def box21932_8_gram41_run0 : Option (Grid 12) := box21932_8_gram41_run0Rows.map Grid.ofRows
private theorem box21932_8_gram41_run0_eq : (box21932_8_gram35_right.bind (run row21932Orientation.signs 2 0x54314321)) = box21932_8_gram41_run0 := by decide +kernel

private theorem box21932_8_gram41_run : box21932_8_gram35_right.bind (run row21932Orientation.signs 2 0x54314321) = box21932_8_gram41_run0 :=
  box21932_8_gram41_run0_eq

private def box21932_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram41_run0 0 0 2 4 (-74912152061080) false).map Grid.toRows)
private def box21932_8_gram41_left : Option (Grid 12) := box21932_8_gram41_leftRows.map Grid.ofRows
private theorem box21932_8_gram41_left_eq : splitChild? row21932Orientation.signs box21932_8_gram41_run0 0 0 2 4 (-74912152061080) false = box21932_8_gram41_left := by decide +kernel

private def box21932_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram41_run0 0 0 2 4 (-74912152061080) true).map Grid.toRows)
private def box21932_8_gram41_right : Option (Grid 12) := box21932_8_gram41_rightRows.map Grid.ofRows
private theorem box21932_8_gram41_right_eq : splitChild? row21932Orientation.signs box21932_8_gram41_run0 0 0 2 4 (-74912152061080) true = box21932_8_gram41_right := by decide +kernel

private def box21932_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram41_left.bind (run row21932Orientation.signs 5 0xa2749764617276427142))).map Grid.toRows)
private def box21932_8_gram42_run0 : Option (Grid 12) := box21932_8_gram42_run0Rows.map Grid.ofRows
private theorem box21932_8_gram42_run0_eq : (box21932_8_gram41_left.bind (run row21932Orientation.signs 5 0xa2749764617276427142)) = box21932_8_gram42_run0 := by decide +kernel

private theorem box21932_8_gram42_run : box21932_8_gram41_left.bind (run row21932Orientation.signs 5 0xa2749764617276427142) = box21932_8_gram42_run0 :=
  box21932_8_gram42_run0_eq

private def box21932_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram42_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21932_8_gram42_left : Option (Grid 12) := box21932_8_gram42_leftRows.map Grid.ofRows
private theorem box21932_8_gram42_left_eq : splitChild? row21932Orientation.signs box21932_8_gram42_run0 0 0 1 2 (92919088964973) false = box21932_8_gram42_left := by decide +kernel

private def box21932_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram42_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21932_8_gram42_right : Option (Grid 12) := box21932_8_gram42_rightRows.map Grid.ofRows
private theorem box21932_8_gram42_right_eq : splitChild? row21932Orientation.signs box21932_8_gram42_run0 0 0 1 2 (92919088964973) true = box21932_8_gram42_right := by decide +kernel

private def box21932_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram42_left.bind (run row21932Orientation.signs 21 0x85719460a587a086853275328132803286718271a7439043867271426142732153214321502140213210))).map Grid.toRows)
private def box21932_8_gram43_run0 : Option (Grid 12) := box21932_8_gram43_run0Rows.map Grid.ofRows
private theorem box21932_8_gram43_run0_eq : (box21932_8_gram42_left.bind (run row21932Orientation.signs 21 0x85719460a587a086853275328132803286718271a7439043867271426142732153214321502140213210)) = box21932_8_gram43_run0 := by decide +kernel

private theorem box21932_8_gram43_run : box21932_8_gram42_left.bind (run row21932Orientation.signs 21 0x85719460a587a086853275328132803286718271a7439043867271426142732153214321502140213210) = box21932_8_gram43_run0 :=
  box21932_8_gram43_run0_eq

private def box21932_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram43_run0 0 0 2 4 (-80180263827379) false).map Grid.toRows)
private def box21932_8_gram43_left : Option (Grid 12) := box21932_8_gram43_leftRows.map Grid.ofRows
private theorem box21932_8_gram43_left_eq : splitChild? row21932Orientation.signs box21932_8_gram43_run0 0 0 2 4 (-80180263827379) false = box21932_8_gram43_left := by decide +kernel

private def box21932_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram43_run0 0 0 2 4 (-80180263827379) true).map Grid.toRows)
private def box21932_8_gram43_right : Option (Grid 12) := box21932_8_gram43_rightRows.map Grid.ofRows
private theorem box21932_8_gram43_right_eq : splitChild? row21932Orientation.signs box21932_8_gram43_run0 0 0 2 4 (-80180263827379) true = box21932_8_gram43_right := by decide +kernel

private def box21932_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram43_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a05495baa5b9a587a9b5a784954390438432957185718271a96097609460a587a086a674a054a743904360727642734271427042403154214321))).map Grid.toRows)
private def box21932_8_gram44_run0 : Option (Grid 12) := box21932_8_gram44_run0Rows.map Grid.ofRows
private theorem box21932_8_gram44_run0_eq : (box21932_8_gram43_left.bind (run row21932Orientation.signs 32 0xa096a9b5a674a754a05495baa5b9a587a9b5a784954390438432957185718271a96097609460a587a086a674a054a743904360727642734271427042403154214321)) = box21932_8_gram44_run0 := by decide +kernel

private def box21932_8_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram44_run0.bind (run row21932Orientation.signs 1 0xa096))).map Grid.toRows)
private def box21932_8_gram44_run32 : Option (Grid 12) := box21932_8_gram44_run32Rows.map Grid.ofRows
private theorem box21932_8_gram44_run32_eq : (box21932_8_gram44_run0.bind (run row21932Orientation.signs 1 0xa096)) = box21932_8_gram44_run32 := by decide +kernel

private theorem box21932_8_gram44_run : box21932_8_gram43_left.bind (run row21932Orientation.signs 33 0xa096a9b5a674a754a05495baa5b9a587a9b5a784954390438432957185718271a96097609460a587a086a674a054a743904360727642734271427042403154214321) = box21932_8_gram44_run32 :=
  run_from_eq row21932Orientation.signs 32 1 0xa096a9b5a674a754a05495baa5b9a587a9b5a784954390438432957185718271a96097609460a587a086a674a054a743904360727642734271427042403154214321 box21932_8_gram44_run0_eq (box21932_8_gram44_run32_eq)

def box21932_8_gram44 : Tree 12 := .close 33 0xa096a9b5a674a754a05495baa5b9a587a9b5a784954390438432957185718271a96097609460a587a086a674a054a743904360727642734271427042403154214321
private theorem box21932_8_gram44_checked : box21932_8_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram44_run (by decide +kernel)

private def box21932_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram43_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a7539543946095baa5b9a587a9b5a78495439043a3427532843285718271a9609460a2409510a587a0868675a054a7439043607276426542734271427042405154214321))).map Grid.toRows)
private def box21932_8_gram45_run0 : Option (Grid 12) := box21932_8_gram45_run0Rows.map Grid.ofRows
private theorem box21932_8_gram45_run0_eq : (box21932_8_gram43_right.bind (run row21932Orientation.signs 32 0x40a9a096a9b5a674a054a7539543946095baa5b9a587a9b5a78495439043a3427532843285718271a9609460a2409510a587a0868675a054a7439043607276426542734271427042405154214321)) = box21932_8_gram45_run0 := by decide +kernel

private def box21932_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram45_run0.bind (run row21932Orientation.signs 7 0x40a9a096a9b5a674a054a7539543))).map Grid.toRows)
private def box21932_8_gram45_run32 : Option (Grid 12) := box21932_8_gram45_run32Rows.map Grid.ofRows
private theorem box21932_8_gram45_run32_eq : (box21932_8_gram45_run0.bind (run row21932Orientation.signs 7 0x40a9a096a9b5a674a054a7539543)) = box21932_8_gram45_run32 := by decide +kernel

private theorem box21932_8_gram45_run : box21932_8_gram43_right.bind (run row21932Orientation.signs 39 0x40a9a096a9b5a674a054a7539543946095baa5b9a587a9b5a78495439043a3427532843285718271a9609460a2409510a587a0868675a054a7439043607276426542734271427042405154214321) = box21932_8_gram45_run32 :=
  run_from_eq row21932Orientation.signs 32 7 0x40a9a096a9b5a674a054a7539543946095baa5b9a587a9b5a78495439043a3427532843285718271a9609460a2409510a587a0868675a054a7439043607276426542734271427042405154214321 box21932_8_gram45_run0_eq (box21932_8_gram45_run32_eq)

def box21932_8_gram45 : Tree 12 := .close 39 0x40a9a096a9b5a674a054a7539543946095baa5b9a587a9b5a78495439043a3427532843285718271a9609460a2409510a587a0868675a054a7439043607276426542734271427042405154214321
private theorem box21932_8_gram45_checked : box21932_8_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram45_run (by decide +kernel)

def box21932_8_gram43 : Tree 12 := .split 21 0x85719460a587a086853275328132803286718271a7439043867271426142732153214321502140213210 2 4 (-80180263827379) box21932_8_gram44 box21932_8_gram45
private theorem box21932_8_gram43_checked : box21932_8_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram43_run box21932_8_gram43_left_eq box21932_8_gram43_right_eq box21932_8_gram44_checked box21932_8_gram45_checked

private def box21932_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram42_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210a587a0867385a784a054a57391639243a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_8_gram46_run0 : Option (Grid 12) := box21932_8_gram46_run0Rows.map Grid.ofRows
private theorem box21932_8_gram46_run0_eq : (box21932_8_gram42_right.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210a587a0867385a784a054a57391639243a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210)) = box21932_8_gram46_run0 := by decide +kernel

private def box21932_8_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram46_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210))).map Grid.toRows)
private def box21932_8_gram46_run32 : Option (Grid 12) := box21932_8_gram46_run32Rows.map Grid.ofRows
private theorem box21932_8_gram46_run32_eq : (box21932_8_gram46_run0.bind (run row21932Orientation.signs 32 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210)) = box21932_8_gram46_run32 := by decide +kernel

private def box21932_8_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram46_run32.bind (run row21932Orientation.signs 18 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9))).map Grid.toRows)
private def box21932_8_gram46_run64 : Option (Grid 12) := box21932_8_gram46_run64Rows.map Grid.ofRows
private theorem box21932_8_gram46_run64_eq : (box21932_8_gram46_run32.bind (run row21932Orientation.signs 18 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9)) = box21932_8_gram46_run64 := by decide +kernel

private theorem box21932_8_gram46_run : box21932_8_gram42_right.bind (run row21932Orientation.signs 82 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210a587a0867385a784a054a57391639243a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210) = box21932_8_gram46_run64 :=
  run_from_eq row21932Orientation.signs 32 50 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210a587a0867385a784a054a57391639243a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210 box21932_8_gram46_run0_eq (run_from_eq row21932Orientation.signs 32 18 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210 box21932_8_gram46_run32_eq (box21932_8_gram46_run64_eq))

def box21932_8_gram46 : Tree 12 := .close 82 0x95baa5b9a587a9b5957397628532753282719761852173215321a9609240321095baa5b9a587a086a9b57385a674a0549573924391438672607297627142614285327532813270328271976140518231852154217321532143215021a960946021303210a587a0867385a784a054a57391639243a043867263726072a3427142614270428532753284328132703282714051853182315421732153214321502121303210
private theorem box21932_8_gram46_checked : box21932_8_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram46_run (by decide +kernel)

def box21932_8_gram42 : Tree 12 := .split 5 0xa2749764617276427142 1 2 (92919088964973) box21932_8_gram43 box21932_8_gram46
private theorem box21932_8_gram42_checked : box21932_8_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box21932_8_gram42_run box21932_8_gram42_left_eq box21932_8_gram42_right_eq box21932_8_gram43_checked box21932_8_gram46_checked

private def box21932_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram41_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421))).map Grid.toRows)
private def box21932_8_gram47_run0 : Option (Grid 12) := box21932_8_gram47_run0Rows.map Grid.ofRows
private theorem box21932_8_gram47_run0_eq : (box21932_8_gram41_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421)) = box21932_8_gram47_run0 := by decide +kernel

private theorem box21932_8_gram47_run : box21932_8_gram41_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421) = box21932_8_gram47_run0 :=
  box21932_8_gram47_run0_eq

private def box21932_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram47_run0 0 0 1 2 (92919088964973) false).map Grid.toRows)
private def box21932_8_gram47_left : Option (Grid 12) := box21932_8_gram47_leftRows.map Grid.ofRows
private theorem box21932_8_gram47_left_eq : splitChild? row21932Orientation.signs box21932_8_gram47_run0 0 0 1 2 (92919088964973) false = box21932_8_gram47_left := by decide +kernel

private def box21932_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_8_gram47_run0 0 0 1 2 (92919088964973) true).map Grid.toRows)
private def box21932_8_gram47_right : Option (Grid 12) := box21932_8_gram47_rightRows.map Grid.ofRows
private theorem box21932_8_gram47_right_eq : splitChild? row21932Orientation.signs box21932_8_gram47_run0 0 0 1 2 (92919088964973) true = box21932_8_gram47_right := by decide +kernel

private def box21932_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram47_left.bind (run row21932Orientation.signs 32 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671857182719460a9409540a586a086904365728532753281328032867182719460a164716490436072654273426142704281324051542173215321432150213210))).map Grid.toRows)
private def box21932_8_gram48_run0 : Option (Grid 12) := box21932_8_gram48_run0Rows.map Grid.ofRows
private theorem box21932_8_gram48_run0_eq : (box21932_8_gram47_left.bind (run row21932Orientation.signs 32 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671857182719460a9409540a586a086904365728532753281328032867182719460a164716490436072654273426142704281324051542173215321432150213210)) = box21932_8_gram48_run0 := by decide +kernel

private def box21932_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram48_run0.bind (run row21932Orientation.signs 26 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671))).map Grid.toRows)
private def box21932_8_gram48_run32 : Option (Grid 12) := box21932_8_gram48_run32Rows.map Grid.ofRows
private theorem box21932_8_gram48_run32_eq : (box21932_8_gram48_run0.bind (run row21932Orientation.signs 26 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671)) = box21932_8_gram48_run32 := by decide +kernel

private theorem box21932_8_gram48_run : box21932_8_gram47_left.bind (run row21932Orientation.signs 58 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671857182719460a9409540a586a086904365728532753281328032867182719460a164716490436072654273426142704281324051542173215321432150213210) = box21932_8_gram48_run32 :=
  run_from_eq row21932Orientation.signs 32 26 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671857182719460a9409540a586a086904365728532753281328032867182719460a164716490436072654273426142704281324051542173215321432150213210 box21932_8_gram48_run0_eq (box21932_8_gram48_run32_eq)

def box21932_8_gram48 : Tree 12 := .close 58 0xa5b9a58785a6a9b5a751a96095baa5b9a587a9b5a765a154a054a94095baa5b9a9b5a054a940a5b9a586a086a054954385328671857182719460a9409540a586a086904365728532753281328032867182719460a164716490436072654273426142704281324051542173215321432150213210
private theorem box21932_8_gram48_checked : box21932_8_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box21932_8_gram48_run (by decide +kernel)

private def box21932_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram47_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a960946021303210a587a08673858675a784a054a5739143a0439043637260726542a34271426142704285327532843281328271405182315421732153214321502121303210))).map Grid.toRows)
private def box21932_8_gram49_run0 : Option (Grid 12) := box21932_8_gram49_run0Rows.map Grid.ofRows
private theorem box21932_8_gram49_run0_eq : (box21932_8_gram47_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a960946021303210a587a08673858675a784a054a5739143a0439043637260726542a34271426142704285327532843281328271405182315421732153214321502121303210)) = box21932_8_gram49_run0 := by decide +kernel

private def box21932_8_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_8_gram49_run0.bind (run row21932Orientation.signs 21 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a96094602130))).map Grid.toRows)
private def box21932_8_gram49_run32 : Option (Grid 12) := box21932_8_gram49_run32Rows.map Grid.ofRows
private theorem box21932_8_gram49_run32_eq : (box21932_8_gram49_run0.bind (run row21932Orientation.signs 21 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a96094602130)) = box21932_8_gram49_run32 := by decide +kernel

private theorem box21932_8_gram49_run : box21932_8_gram47_right.bind (run row21932Orientation.signs 53 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a960946021303210a587a08673858675a784a054a5739143a0439043637260726542a34271426142704285327532843281328271405182315421732153214321502121303210) = box21932_8_gram49_run32 :=
  run_from_eq row21932Orientation.signs 32 21 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a960946021303210a587a08673858675a784a054a5739143a0439043637260726542a34271426142704285327532843281328271405182315421732153214321502121303210 box21932_8_gram49_run0_eq (box21932_8_gram49_run32_eq)

def box21932_8_gram49 : Tree 12 := .close 53 0x659395baa5b9a587a9b5a784957395438532753265328432857182719761732153214321a960946021303210a587a08673858675a784a054a5739143a0439043637260726542a34271426142704285327532843281328271405182315421732153214321502121303210
private theorem box21932_8_gram49_checked : box21932_8_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box21932_8_gram49_run (by decide +kernel)

def box21932_8_gram47 : Tree 12 := .split 10 0x9460a264a0648672617260727642704240515421 1 2 (92919088964973) box21932_8_gram48 box21932_8_gram49
private theorem box21932_8_gram47_checked : box21932_8_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram47_run box21932_8_gram47_left_eq box21932_8_gram47_right_eq box21932_8_gram48_checked box21932_8_gram49_checked

def box21932_8_gram41 : Tree 12 := .split 2 0x54314321 2 4 (-74912152061080) box21932_8_gram42 box21932_8_gram47
private theorem box21932_8_gram41_checked : box21932_8_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram35_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram41_run box21932_8_gram41_left_eq box21932_8_gram41_right_eq box21932_8_gram42_checked box21932_8_gram47_checked

def box21932_8_gram35 : Tree 12 := .split 23 0x73215021713280327032827132107532813282718231732121303210813282718231213032102130321021303210 2 4 (-85448375593677) box21932_8_gram36 box21932_8_gram41
theorem box21932_8_gram35_checked : box21932_8_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_8_gram35_run box21932_8_gram35_left_eq box21932_8_gram35_right_eq box21932_8_gram36_checked box21932_8_gram41_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
