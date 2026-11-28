module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21932Box09.Bounds

/-! # Gram checks for row 21932 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21932_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram15_right.bind (run row21932Orientation.signs 28 0x7032537182317321502121303210753281327132827182317321213032108132827121303210813282718231213032102130321021303210))).map Grid.toRows)
private def box21932_9_gram35_run0 : Option (Grid 12) := box21932_9_gram35_run0Rows.map Grid.ofRows
private theorem box21932_9_gram35_run0_eq : (box21932_9_gram15_right.bind (run row21932Orientation.signs 28 0x7032537182317321502121303210753281327132827182317321213032108132827121303210813282718231213032102130321021303210)) = box21932_9_gram35_run0 := by decide +kernel

private theorem box21932_9_gram35_run : box21932_9_gram15_right.bind (run row21932Orientation.signs 28 0x7032537182317321502121303210753281327132827182317321213032108132827121303210813282718231213032102130321021303210) = box21932_9_gram35_run0 :=
  box21932_9_gram35_run0_eq

private def box21932_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram35_run0 0 0 2 4 (-85777541549179) false).map Grid.toRows)
private def box21932_9_gram35_left : Option (Grid 12) := box21932_9_gram35_leftRows.map Grid.ofRows
private theorem box21932_9_gram35_left_eq : splitChild? row21932Orientation.signs box21932_9_gram35_run0 0 0 2 4 (-85777541549179) false = box21932_9_gram35_left := by decide +kernel

private def box21932_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram35_run0 0 0 2 4 (-85777541549179) true).map Grid.toRows)
private def box21932_9_gram35_right : Option (Grid 12) := box21932_9_gram35_rightRows.map Grid.ofRows
private theorem box21932_9_gram35_right_eq : splitChild? row21932Orientation.signs box21932_9_gram35_run0 0 0 2 4 (-85777541549179) true = box21932_9_gram35_right := by decide +kernel

private def box21932_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram35_left.bind (run row21932Orientation.signs 7 0x9460a274a7434372803282714321))).map Grid.toRows)
private def box21932_9_gram36_run0 : Option (Grid 12) := box21932_9_gram36_run0Rows.map Grid.ofRows
private theorem box21932_9_gram36_run0_eq : (box21932_9_gram35_left.bind (run row21932Orientation.signs 7 0x9460a274a7434372803282714321)) = box21932_9_gram36_run0 := by decide +kernel

private theorem box21932_9_gram36_run : box21932_9_gram35_left.bind (run row21932Orientation.signs 7 0x9460a274a7434372803282714321) = box21932_9_gram36_run0 :=
  box21932_9_gram36_run0_eq

private def box21932_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram36_run0 0 0 2 4 (-96187563997056) false).map Grid.toRows)
private def box21932_9_gram36_left : Option (Grid 12) := box21932_9_gram36_leftRows.map Grid.ofRows
private theorem box21932_9_gram36_left_eq : splitChild? row21932Orientation.signs box21932_9_gram36_run0 0 0 2 4 (-96187563997056) false = box21932_9_gram36_left := by decide +kernel

private def box21932_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram36_run0 0 0 2 4 (-96187563997056) true).map Grid.toRows)
private def box21932_9_gram36_right : Option (Grid 12) := box21932_9_gram36_rightRows.map Grid.ofRows
private theorem box21932_9_gram36_right_eq : splitChild? row21932Orientation.signs box21932_9_gram36_run0 0 0 2 4 (-96187563997056) true = box21932_9_gram36_right := by decide +kernel

private def box21932_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram36_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321))).map Grid.toRows)
private def box21932_9_gram37_run0 : Option (Grid 12) := box21932_9_gram37_run0Rows.map Grid.ofRows
private theorem box21932_9_gram37_run0_eq : (box21932_9_gram36_left.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321)) = box21932_9_gram37_run0 := by decide +kernel

private def box21932_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram37_run0.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342))).map Grid.toRows)
private def box21932_9_gram37_run32 : Option (Grid 12) := box21932_9_gram37_run32Rows.map Grid.ofRows
private theorem box21932_9_gram37_run32_eq : (box21932_9_gram37_run0.bind (run row21932Orientation.signs 32 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342)) = box21932_9_gram37_run32 := by decide +kernel

private def box21932_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram37_run32.bind (run row21932Orientation.signs 16 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a960))).map Grid.toRows)
private def box21932_9_gram37_run64 : Option (Grid 12) := box21932_9_gram37_run64Rows.map Grid.ofRows
private theorem box21932_9_gram37_run64_eq : (box21932_9_gram37_run32.bind (run row21932Orientation.signs 16 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a960)) = box21932_9_gram37_run64 := by decide +kernel

private theorem box21932_9_gram37_run : box21932_9_gram36_left.bind (run row21932Orientation.signs 80 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321) = box21932_9_gram37_run64 :=
  run_from_eq row21932Orientation.signs 32 48 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321 box21932_9_gram37_run0_eq (run_from_eq row21932Orientation.signs 32 16 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342 box21932_9_gram37_run32_eq (box21932_9_gram37_run64_eq))

def box21932_9_gram37 : Tree 12 := .close 80 0x53baa5b9b3a9a396a9b59573976095baa5b9a9b5957397627042a5324031a9609760921095baa5b9a086a9b5869395739163a24343a297627042a5329871537140316190a9609760921095baa086a9b571a4869395739163a24343a29762a342a1427042a532a1329871957140316190a9609760926091609210a086a674a27497649163a743a243867263724372617260727642a3426142a042704240314321
private theorem box21932_9_gram37_checked : box21932_9_gram37.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram37_run (by decide +kernel)

private def box21932_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram36_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240))).map Grid.toRows)
private def box21932_9_gram38_run0 : Option (Grid 12) := box21932_9_gram38_run0Rows.map Grid.ofRows
private theorem box21932_9_gram38_run0_eq : (box21932_9_gram36_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240)) = box21932_9_gram38_run0 := by decide +kernel

private theorem box21932_9_gram38_run : box21932_9_gram36_right.bind (run row21932Orientation.signs 7 0x60727642a0427042543240319240) = box21932_9_gram38_run0 :=
  box21932_9_gram38_run0_eq

private def box21932_9_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram38_run0 0 0 1 2 (93675942609073) false).map Grid.toRows)
private def box21932_9_gram38_left : Option (Grid 12) := box21932_9_gram38_leftRows.map Grid.ofRows
private theorem box21932_9_gram38_left_eq : splitChild? row21932Orientation.signs box21932_9_gram38_run0 0 0 1 2 (93675942609073) false = box21932_9_gram38_left := by decide +kernel

private def box21932_9_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram38_run0 0 0 1 2 (93675942609073) true).map Grid.toRows)
private def box21932_9_gram38_right : Option (Grid 12) := box21932_9_gram38_rightRows.map Grid.ofRows
private theorem box21932_9_gram38_right_eq : splitChild? row21932Orientation.signs box21932_9_gram38_run0 0 0 1 2 (93675942609073) true = box21932_9_gram38_right := by decide +kernel

private def box21932_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram38_left.bind (run row21932Orientation.signs 32 0xa53286718271a960a086a674a2748672a342a042a73281328032867182719761a2747164914386729762a3426142a7327532813282719460a274a2436172a34273428132823140317321532143213210))).map Grid.toRows)
private def box21932_9_gram39_run0 : Option (Grid 12) := box21932_9_gram39_run0Rows.map Grid.ofRows
private theorem box21932_9_gram39_run0_eq : (box21932_9_gram38_left.bind (run row21932Orientation.signs 32 0xa53286718271a960a086a674a2748672a342a042a73281328032867182719761a2747164914386729762a3426142a7327532813282719460a274a2436172a34273428132823140317321532143213210)) = box21932_9_gram39_run0 := by decide +kernel

private def box21932_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram39_run0.bind (run row21932Orientation.signs 8 0xa53286718271a960a086a674a2748672))).map Grid.toRows)
private def box21932_9_gram39_run32 : Option (Grid 12) := box21932_9_gram39_run32Rows.map Grid.ofRows
private theorem box21932_9_gram39_run32_eq : (box21932_9_gram39_run0.bind (run row21932Orientation.signs 8 0xa53286718271a960a086a674a2748672)) = box21932_9_gram39_run32 := by decide +kernel

private theorem box21932_9_gram39_run : box21932_9_gram38_left.bind (run row21932Orientation.signs 40 0xa53286718271a960a086a674a2748672a342a042a73281328032867182719761a2747164914386729762a3426142a7327532813282719460a274a2436172a34273428132823140317321532143213210) = box21932_9_gram39_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa53286718271a960a086a674a2748672a342a042a73281328032867182719761a2747164914386729762a3426142a7327532813282719460a274a2436172a34273428132823140317321532143213210 box21932_9_gram39_run0_eq (box21932_9_gram39_run32_eq)

private def box21932_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram39_run32 0 0 2 4 (-90982552773118) false).map Grid.toRows)
private def box21932_9_gram39_left : Option (Grid 12) := box21932_9_gram39_leftRows.map Grid.ofRows
private theorem box21932_9_gram39_left_eq : splitChild? row21932Orientation.signs box21932_9_gram39_run32 0 0 2 4 (-90982552773118) false = box21932_9_gram39_left := by decide +kernel

private def box21932_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram39_run32 0 0 2 4 (-90982552773118) true).map Grid.toRows)
private def box21932_9_gram39_right : Option (Grid 12) := box21932_9_gram39_rightRows.map Grid.ofRows
private theorem box21932_9_gram39_right_eq : splitChild? row21932Orientation.signs box21932_9_gram39_run32 0 0 2 4 (-90982552773118) true = box21932_9_gram39_right := by decide +kernel

private def box21932_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram39_left.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59573a5329761a960a5b9a086a9b5a674a27495739163a7439543a243637260727642a34273427142614254214321))).map Grid.toRows)
private def box21932_9_gram40_run0 : Option (Grid 12) := box21932_9_gram40_run0Rows.map Grid.ofRows
private theorem box21932_9_gram40_run0_eq : (box21932_9_gram39_left.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59573a5329761a960a5b9a086a9b5a674a27495739163a7439543a243637260727642a34273427142614254214321)) = box21932_9_gram40_run0 := by decide +kernel

private theorem box21932_9_gram40_run : box21932_9_gram39_left.bind (run row21932Orientation.signs 26 0x95baa5b9a9b59573a5329761a960a5b9a086a9b5a674a27495739163a7439543a243637260727642a34273427142614254214321) = box21932_9_gram40_run0 :=
  box21932_9_gram40_run0_eq

def box21932_9_gram40 : Tree 12 := .close 26 0x95baa5b9a9b59573a5329761a960a5b9a086a9b5a674a27495739163a7439543a243637260727642a34273427142614254214321
private theorem box21932_9_gram40_checked : box21932_9_gram40.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram40_run (by decide +kernel)

private def box21932_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram39_right.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a9b5957390439762a5329761a9609460926095baa5b9a086a9b5a674a274716495739163a7439543a243924390438672637260727642a342734261427042403154214321))).map Grid.toRows)
private def box21932_9_gram41_run0 : Option (Grid 12) := box21932_9_gram41_run0Rows.map Grid.ofRows
private theorem box21932_9_gram41_run0_eq : (box21932_9_gram39_right.bind (run row21932Orientation.signs 32 0x9453946095baa5b9a9b5957390439762a5329761a9609460926095baa5b9a086a9b5a674a274716495739163a7439543a243924390438672637260727642a342734261427042403154214321)) = box21932_9_gram41_run0 := by decide +kernel

private def box21932_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram41_run0.bind (run row21932Orientation.signs 6 0x9453946095baa5b9a9b59573))).map Grid.toRows)
private def box21932_9_gram41_run32 : Option (Grid 12) := box21932_9_gram41_run32Rows.map Grid.ofRows
private theorem box21932_9_gram41_run32_eq : (box21932_9_gram41_run0.bind (run row21932Orientation.signs 6 0x9453946095baa5b9a9b59573)) = box21932_9_gram41_run32 := by decide +kernel

private theorem box21932_9_gram41_run : box21932_9_gram39_right.bind (run row21932Orientation.signs 38 0x9453946095baa5b9a9b5957390439762a5329761a9609460926095baa5b9a086a9b5a674a274716495739163a7439543a243924390438672637260727642a342734261427042403154214321) = box21932_9_gram41_run32 :=
  run_from_eq row21932Orientation.signs 32 6 0x9453946095baa5b9a9b5957390439762a5329761a9609460926095baa5b9a086a9b5a674a274716495739163a7439543a243924390438672637260727642a342734261427042403154214321 box21932_9_gram41_run0_eq (box21932_9_gram41_run32_eq)

def box21932_9_gram41 : Tree 12 := .close 38 0x9453946095baa5b9a9b5957390439762a5329761a9609460926095baa5b9a086a9b5a674a274716495739163a7439543a243924390438672637260727642a342734261427042403154214321
private theorem box21932_9_gram41_checked : box21932_9_gram41.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram39_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram41_run (by decide +kernel)

def box21932_9_gram39 : Tree 12 := .split 40 0xa53286718271a960a086a674a2748672a342a042a73281328032867182719761a2747164914386729762a3426142a7327532813282719460a274a2436172a34273428132823140317321532143213210 2 4 (-90982552773118) box21932_9_gram40 box21932_9_gram41
private theorem box21932_9_gram39_checked : box21932_9_gram39.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram38_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram39_run box21932_9_gram39_left_eq box21932_9_gram39_right_eq box21932_9_gram40_checked box21932_9_gram41_checked

private def box21932_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595739762a5327532976173215321a9609260213092103210a674a2749163a743a243a0436372617260729762a34261427132703273214321402121303210))).map Grid.toRows)
private def box21932_9_gram42_run0 : Option (Grid 12) := box21932_9_gram42_run0Rows.map Grid.ofRows
private theorem box21932_9_gram42_run0_eq : (box21932_9_gram38_right.bind (run row21932Orientation.signs 32 0x95baa5b9a9b595739762a5327532976173215321a9609260213092103210a674a2749163a743a243a0436372617260729762a34261427132703273214321402121303210)) = box21932_9_gram42_run0 := by decide +kernel

private def box21932_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram42_run0.bind (run row21932Orientation.signs 2 0x95baa5b9))).map Grid.toRows)
private def box21932_9_gram42_run32 : Option (Grid 12) := box21932_9_gram42_run32Rows.map Grid.ofRows
private theorem box21932_9_gram42_run32_eq : (box21932_9_gram42_run0.bind (run row21932Orientation.signs 2 0x95baa5b9)) = box21932_9_gram42_run32 := by decide +kernel

private theorem box21932_9_gram42_run : box21932_9_gram38_right.bind (run row21932Orientation.signs 34 0x95baa5b9a9b595739762a5327532976173215321a9609260213092103210a674a2749163a743a243a0436372617260729762a34261427132703273214321402121303210) = box21932_9_gram42_run32 :=
  run_from_eq row21932Orientation.signs 32 2 0x95baa5b9a9b595739762a5327532976173215321a9609260213092103210a674a2749163a743a243a0436372617260729762a34261427132703273214321402121303210 box21932_9_gram42_run0_eq (box21932_9_gram42_run32_eq)

def box21932_9_gram42 : Tree 12 := .close 34 0x95baa5b9a9b595739762a5327532976173215321a9609260213092103210a674a2749163a743a243a0436372617260729762a34261427132703273214321402121303210
private theorem box21932_9_gram42_checked : box21932_9_gram42.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram38_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram42_run (by decide +kernel)

def box21932_9_gram38 : Tree 12 := .split 7 0x60727642a0427042543240319240 1 2 (93675942609073) box21932_9_gram39 box21932_9_gram42
private theorem box21932_9_gram38_checked : box21932_9_gram38.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram38_run box21932_9_gram38_left_eq box21932_9_gram38_right_eq box21932_9_gram39_checked box21932_9_gram42_checked

def box21932_9_gram36 : Tree 12 := .split 7 0x9460a274a7434372803282714321 2 4 (-96187563997056) box21932_9_gram37 box21932_9_gram38
private theorem box21932_9_gram36_checked : box21932_9_gram36.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram35_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram36_run box21932_9_gram36_left_eq box21932_9_gram36_right_eq box21932_9_gram37_checked box21932_9_gram38_checked

private def box21932_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram35_right.bind (run row21932Orientation.signs 2 0x54324321))).map Grid.toRows)
private def box21932_9_gram43_run0 : Option (Grid 12) := box21932_9_gram43_run0Rows.map Grid.ofRows
private theorem box21932_9_gram43_run0_eq : (box21932_9_gram35_right.bind (run row21932Orientation.signs 2 0x54324321)) = box21932_9_gram43_run0 := by decide +kernel

private theorem box21932_9_gram43_run : box21932_9_gram35_right.bind (run row21932Orientation.signs 2 0x54324321) = box21932_9_gram43_run0 :=
  box21932_9_gram43_run0_eq

private def box21932_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram43_run0 0 0 2 4 (-75367519101302) false).map Grid.toRows)
private def box21932_9_gram43_left : Option (Grid 12) := box21932_9_gram43_leftRows.map Grid.ofRows
private theorem box21932_9_gram43_left_eq : splitChild? row21932Orientation.signs box21932_9_gram43_run0 0 0 2 4 (-75367519101302) false = box21932_9_gram43_left := by decide +kernel

private def box21932_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram43_run0 0 0 2 4 (-75367519101302) true).map Grid.toRows)
private def box21932_9_gram43_right : Option (Grid 12) := box21932_9_gram43_rightRows.map Grid.ofRows
private theorem box21932_9_gram43_right_eq : splitChild? row21932Orientation.signs box21932_9_gram43_run0 0 0 2 4 (-75367519101302) true = box21932_9_gram43_right := by decide +kernel

private def box21932_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram43_left.bind (run row21932Orientation.signs 6 0x976292406172764271424051))).map Grid.toRows)
private def box21932_9_gram44_run0 : Option (Grid 12) := box21932_9_gram44_run0Rows.map Grid.ofRows
private theorem box21932_9_gram44_run0_eq : (box21932_9_gram43_left.bind (run row21932Orientation.signs 6 0x976292406172764271424051)) = box21932_9_gram44_run0 := by decide +kernel

private theorem box21932_9_gram44_run : box21932_9_gram43_left.bind (run row21932Orientation.signs 6 0x976292406172764271424051) = box21932_9_gram44_run0 :=
  box21932_9_gram44_run0_eq

private def box21932_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram44_run0 0 0 1 2 (93675942609073) false).map Grid.toRows)
private def box21932_9_gram44_left : Option (Grid 12) := box21932_9_gram44_leftRows.map Grid.ofRows
private theorem box21932_9_gram44_left_eq : splitChild? row21932Orientation.signs box21932_9_gram44_run0 0 0 1 2 (93675942609073) false = box21932_9_gram44_left := by decide +kernel

private def box21932_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram44_run0 0 0 1 2 (93675942609073) true).map Grid.toRows)
private def box21932_9_gram44_right : Option (Grid 12) := box21932_9_gram44_rightRows.map Grid.ofRows
private theorem box21932_9_gram44_right_eq : splitChild? row21932Orientation.signs box21932_9_gram44_run0 0 0 1 2 (93675942609073) true = box21932_9_gram44_right := by decide +kernel

private def box21932_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram44_left.bind (run row21932Orientation.signs 27 0x867185719460753281328271a587a086a743867260727342714261427042853275328132803240518531542173215321432150213210))).map Grid.toRows)
private def box21932_9_gram45_run0 : Option (Grid 12) := box21932_9_gram45_run0Rows.map Grid.ofRows
private theorem box21932_9_gram45_run0_eq : (box21932_9_gram44_left.bind (run row21932Orientation.signs 27 0x867185719460753281328271a587a086a743867260727342714261427042853275328132803240518531542173215321432150213210)) = box21932_9_gram45_run0 := by decide +kernel

private theorem box21932_9_gram45_run : box21932_9_gram44_left.bind (run row21932Orientation.signs 27 0x867185719460753281328271a587a086a743867260727342714261427042853275328132803240518531542173215321432150213210) = box21932_9_gram45_run0 :=
  box21932_9_gram45_run0_eq

private def box21932_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram45_run0 0 0 2 4 (-80572530325241) false).map Grid.toRows)
private def box21932_9_gram45_left : Option (Grid 12) := box21932_9_gram45_leftRows.map Grid.ofRows
private theorem box21932_9_gram45_left_eq : splitChild? row21932Orientation.signs box21932_9_gram45_run0 0 0 2 4 (-80572530325241) false = box21932_9_gram45_left := by decide +kernel

private def box21932_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram45_run0 0 0 2 4 (-80572530325241) true).map Grid.toRows)
private def box21932_9_gram45_right : Option (Grid 12) := box21932_9_gram45_rightRows.map Grid.ofRows
private theorem box21932_9_gram45_right_eq : splitChild? row21932Orientation.signs box21932_9_gram45_run0 0 0 2 4 (-80572530325241) true = box21932_9_gram45_right := by decide +kernel

private def box21932_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram45_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a096a9b5a674a054a96095baa5b9a587a9b5a7849543a04284329571857182719761a9609460a587a086a674a274a054a74391439043607276427342714261427042403154214321))).map Grid.toRows)
private def box21932_9_gram46_run0 : Option (Grid 12) := box21932_9_gram46_run0Rows.map Grid.ofRows
private theorem box21932_9_gram46_run0_eq : (box21932_9_gram45_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a096a9b5a674a054a96095baa5b9a587a9b5a7849543a04284329571857182719761a9609460a587a086a674a274a054a74391439043607276427342714261427042403154214321)) = box21932_9_gram46_run0 := by decide +kernel

private def box21932_9_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram46_run0.bind (run row21932Orientation.signs 8 0xa950a94095baa5b9a096a9b5a674a054))).map Grid.toRows)
private def box21932_9_gram46_run32 : Option (Grid 12) := box21932_9_gram46_run32Rows.map Grid.ofRows
private theorem box21932_9_gram46_run32_eq : (box21932_9_gram46_run0.bind (run row21932Orientation.signs 8 0xa950a94095baa5b9a096a9b5a674a054)) = box21932_9_gram46_run32 := by decide +kernel

private theorem box21932_9_gram46_run : box21932_9_gram45_left.bind (run row21932Orientation.signs 40 0xa950a94095baa5b9a096a9b5a674a054a96095baa5b9a587a9b5a7849543a04284329571857182719761a9609460a587a086a674a274a054a74391439043607276427342714261427042403154214321) = box21932_9_gram46_run32 :=
  run_from_eq row21932Orientation.signs 32 8 0xa950a94095baa5b9a096a9b5a674a054a96095baa5b9a587a9b5a7849543a04284329571857182719761a9609460a587a086a674a274a054a74391439043607276427342714261427042403154214321 box21932_9_gram46_run0_eq (box21932_9_gram46_run32_eq)

def box21932_9_gram46 : Tree 12 := .close 40 0xa950a94095baa5b9a096a9b5a674a054a96095baa5b9a587a9b5a7849543a04284329571857182719761a9609460a587a086a674a274a054a74391439043607276427342714261427042403154214321
private theorem box21932_9_gram46_checked : box21932_9_gram46.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram46_run (by decide +kernel)

private def box21932_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram45_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784954390436572753284328132867185718271a96094609510a587a0868675a054a743904363726072764265427342714261427042405154214321))).map Grid.toRows)
private def box21932_9_gram47_run0 : Option (Grid 12) := box21932_9_gram47_run0Rows.map Grid.ofRows
private theorem box21932_9_gram47_run0_eq : (box21932_9_gram45_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784954390436572753284328132867185718271a96094609510a587a0868675a054a743904363726072764265427342714261427042405154214321)) = box21932_9_gram47_run0 := by decide +kernel

private def box21932_9_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram47_run0.bind (run row21932Orientation.signs 15 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587))).map Grid.toRows)
private def box21932_9_gram47_run32 : Option (Grid 12) := box21932_9_gram47_run32Rows.map Grid.ofRows
private theorem box21932_9_gram47_run32_eq : (box21932_9_gram47_run0.bind (run row21932Orientation.signs 15 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587)) = box21932_9_gram47_run32 := by decide +kernel

private theorem box21932_9_gram47_run : box21932_9_gram45_right.bind (run row21932Orientation.signs 47 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784954390436572753284328132867185718271a96094609510a587a0868675a054a743904363726072764265427342714261427042405154214321) = box21932_9_gram47_run32 :=
  run_from_eq row21932Orientation.signs 32 15 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784954390436572753284328132867185718271a96094609510a587a0868675a054a743904363726072764265427342714261427042405154214321 box21932_9_gram47_run0_eq (box21932_9_gram47_run32_eq)

def box21932_9_gram47 : Tree 12 := .close 47 0x659395baa5b9a587a9b5a78495438432857182719460a94095baa5b9a587a086a9b5a784954390436572753284328132867185718271a96094609510a587a0868675a054a743904363726072764265427342714261427042405154214321
private theorem box21932_9_gram47_checked : box21932_9_gram47.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram47_run (by decide +kernel)

def box21932_9_gram45 : Tree 12 := .split 27 0x867185719460753281328271a587a086a743867260727342714261427042853275328132803240518531542173215321432150213210 2 4 (-80572530325241) box21932_9_gram46 box21932_9_gram47
private theorem box21932_9_gram45_checked : box21932_9_gram45.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram45_run box21932_9_gram45_left_eq box21932_9_gram45_right_eq box21932_9_gram46_checked box21932_9_gram47_checked

private def box21932_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram44_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385a784a674a274a054a57380739163a7438672637260726542a3427142614270428532753284328132703282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_9_gram48_run0 : Option (Grid 12) := box21932_9_gram48_run0Rows.map Grid.ofRows
private theorem box21932_9_gram48_run0_eq : (box21932_9_gram44_right.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385a784a674a274a054a57380739163a7438672637260726542a3427142614270428532753284328132703282714051853182315421732153214321502121303210)) = box21932_9_gram48_run0 := by decide +kernel

private def box21932_9_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram48_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385))).map Grid.toRows)
private def box21932_9_gram48_run32 : Option (Grid 12) := box21932_9_gram48_run32Rows.map Grid.ofRows
private theorem box21932_9_gram48_run32_eq : (box21932_9_gram48_run0.bind (run row21932Orientation.signs 32 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385)) = box21932_9_gram48_run32 := by decide +kernel

private def box21932_9_gram48_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram48_run32.bind (run row21932Orientation.signs 17 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095ba))).map Grid.toRows)
private def box21932_9_gram48_run64 : Option (Grid 12) := box21932_9_gram48_run64Rows.map Grid.ofRows
private theorem box21932_9_gram48_run64_eq : (box21932_9_gram48_run32.bind (run row21932Orientation.signs 17 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095ba)) = box21932_9_gram48_run64 := by decide +kernel

private theorem box21932_9_gram48_run : box21932_9_gram44_right.bind (run row21932Orientation.signs 81 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385a784a674a274a054a57380739163a7438672637260726542a3427142614270428532753284328132703282714051853182315421732153214321502121303210) = box21932_9_gram48_run64 :=
  run_from_eq row21932Orientation.signs 32 49 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385a784a674a274a054a57380739163a7438672637260726542a3427142614270428532753284328132703282714051853182315421732153214321502121303210 box21932_9_gram48_run0_eq (run_from_eq row21932Orientation.signs 32 17 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385 box21932_9_gram48_run32_eq (box21932_9_gram48_run64_eq))

def box21932_9_gram48 : Tree 12 := .close 81 0x659395baa5b9a587a9b595736372753285719761852173215321a9602130321095baa5b9a587a086a9b57385a67495738073916371426142a04270428532753265328132867182719761405182318521542173215321a96021303210a587a0867385a784a674a274a054a57380739163a7438672637260726542a3427142614270428532753284328132703282714051853182315421732153214321502121303210
private theorem box21932_9_gram48_checked : box21932_9_gram48.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram48_run (by decide +kernel)

def box21932_9_gram44 : Tree 12 := .split 6 0x976292406172764271424051 1 2 (93675942609073) box21932_9_gram45 box21932_9_gram48
private theorem box21932_9_gram44_checked : box21932_9_gram44.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box21932_9_gram44_run box21932_9_gram44_left_eq box21932_9_gram44_right_eq box21932_9_gram45_checked box21932_9_gram48_checked

private def box21932_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram43_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421))).map Grid.toRows)
private def box21932_9_gram49_run0 : Option (Grid 12) := box21932_9_gram49_run0Rows.map Grid.ofRows
private theorem box21932_9_gram49_run0_eq : (box21932_9_gram43_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421)) = box21932_9_gram49_run0 := by decide +kernel

private theorem box21932_9_gram49_run : box21932_9_gram43_right.bind (run row21932Orientation.signs 10 0x9460a264a0648672617260727642704240515421) = box21932_9_gram49_run0 :=
  box21932_9_gram49_run0_eq

private def box21932_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram49_run0 0 0 1 2 (93675942609073) false).map Grid.toRows)
private def box21932_9_gram49_left : Option (Grid 12) := box21932_9_gram49_leftRows.map Grid.ofRows
private theorem box21932_9_gram49_left_eq : splitChild? row21932Orientation.signs box21932_9_gram49_run0 0 0 1 2 (93675942609073) false = box21932_9_gram49_left := by decide +kernel

private def box21932_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21932Orientation.signs box21932_9_gram49_run0 0 0 1 2 (93675942609073) true).map Grid.toRows)
private def box21932_9_gram49_right : Option (Grid 12) := box21932_9_gram49_rightRows.map Grid.ofRows
private theorem box21932_9_gram49_right_eq : splitChild? row21932Orientation.signs box21932_9_gram49_run0 0 0 1 2 (93675942609073) true = box21932_9_gram49_right := by decide +kernel

private def box21932_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram49_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a9409510a586a0868493904385327532813280328671827198609460a1647164904360726542a3427342614270428132803240518231542173215321432150213210))).map Grid.toRows)
private def box21932_9_gram50_run0 : Option (Grid 12) := box21932_9_gram50_run0Rows.map Grid.ofRows
private theorem box21932_9_gram50_run0_eq : (box21932_9_gram49_left.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a9409510a586a0868493904385327532813280328671827198609460a1647164904360726542a3427342614270428132803240518231542173215321432150213210)) = box21932_9_gram50_run0 := by decide +kernel

private def box21932_9_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram50_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a940))).map Grid.toRows)
private def box21932_9_gram50_run32 : Option (Grid 12) := box21932_9_gram50_run32Rows.map Grid.ofRows
private theorem box21932_9_gram50_run32_eq : (box21932_9_gram50_run0.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a940)) = box21932_9_gram50_run32 := by decide +kernel

private def box21932_9_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram50_run32.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054))).map Grid.toRows)
private def box21932_9_gram50_run64 : Option (Grid 12) := box21932_9_gram50_run64Rows.map Grid.ofRows
private theorem box21932_9_gram50_run64_eq : (box21932_9_gram50_run32.bind (run row21932Orientation.signs 32 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054)) = box21932_9_gram50_run64 := by decide +kernel

private def box21932_9_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram50_run64.bind (run row21932Orientation.signs 21 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271))).map Grid.toRows)
private def box21932_9_gram50_run96 : Option (Grid 12) := box21932_9_gram50_run96Rows.map Grid.ofRows
private theorem box21932_9_gram50_run96_eq : (box21932_9_gram50_run64.bind (run row21932Orientation.signs 21 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271)) = box21932_9_gram50_run96 := by decide +kernel

private theorem box21932_9_gram50_run : box21932_9_gram49_left.bind (run row21932Orientation.signs 117 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a9409510a586a0868493904385327532813280328671827198609460a1647164904360726542a3427342614270428132803240518231542173215321432150213210) = box21932_9_gram50_run96 :=
  run_from_eq row21932Orientation.signs 32 85 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a9409510a586a0868493904385327532813280328671827198609460a1647164904360726542a3427342614270428132803240518231542173215321432150213210 box21932_9_gram50_run0_eq (run_from_eq row21932Orientation.signs 32 53 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a940 box21932_9_gram50_run32_eq (run_from_eq row21932Orientation.signs 32 21 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054 box21932_9_gram50_run64_eq (box21932_9_gram50_run96_eq)))

def box21932_9_gram50 : Tree 12 := .close 117 0xa950a94095baa5b9a58785a6a096a9b5a054a751a960a64095baa5b9a587a9b5a154a054a73285328271a960a24095baa5b9a587a9b5a054a732853281328271a960a24095baa5b9a587a086a9b5a054a7328671a960a240a5b9a9b5a054a940a5b9a587a9b5a784a054853284328132a940a5b9a086a9b5a05486718271a940a5b9a587a086a784a05485328432813286718271a940a5b9a086a054954381328671857182719460a9409510a586a0868493904385327532813280328671827198609460a1647164904360726542a3427342614270428132803240518231542173215321432150213210
private theorem box21932_9_gram50_checked : box21932_9_gram50.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box21932_9_gram50_run (by decide +kernel)

private def box21932_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram49_right.bind (run row21932Orientation.signs 32 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a960946021303210a587a0867385a784a054a57392439143a043904386726072a342714261427042853275328432813282714051853182315421732153214321502121303210))).map Grid.toRows)
private def box21932_9_gram51_run0 : Option (Grid 12) := box21932_9_gram51_run0Rows.map Grid.ofRows
private theorem box21932_9_gram51_run0_eq : (box21932_9_gram49_right.bind (run row21932Orientation.signs 32 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a960946021303210a587a0867385a784a054a57392439143a043904386726072a342714261427042853275328432813282714051853182315421732153214321502121303210)) = box21932_9_gram51_run0 := by decide +kernel

private def box21932_9_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21932_9_gram51_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a96094602130))).map Grid.toRows)
private def box21932_9_gram51_run32 : Option (Grid 12) := box21932_9_gram51_run32Rows.map Grid.ofRows
private theorem box21932_9_gram51_run32_eq : (box21932_9_gram51_run0.bind (run row21932Orientation.signs 23 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a96094602130)) = box21932_9_gram51_run32 := by decide +kernel

private theorem box21932_9_gram51_run : box21932_9_gram49_right.bind (run row21932Orientation.signs 55 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a960946021303210a587a0867385a784a054a57392439143a043904386726072a342714261427042853275328432813282714051853182315421732153214321502121303210) = box21932_9_gram51_run32 :=
  run_from_eq row21932Orientation.signs 32 23 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a960946021303210a587a0867385a784a054a57392439143a043904386726072a342714261427042853275328432813282714051853182315421732153214321502121303210 box21932_9_gram51_run0_eq (box21932_9_gram51_run32_eq)

def box21932_9_gram51 : Tree 12 := .close 55 0xa096a9b5a0549573975390439762924095baa5b9a587a9b595739543976185215421732153214321a960946021303210a587a0867385a784a054a57392439143a043904386726072a342714261427042853275328432813282714051853182315421732153214321502121303210
private theorem box21932_9_gram51_checked : box21932_9_gram51.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box21932_9_gram51_run (by decide +kernel)

def box21932_9_gram49 : Tree 12 := .split 10 0x9460a264a0648672617260727642704240515421 1 2 (93675942609073) box21932_9_gram50 box21932_9_gram51
private theorem box21932_9_gram49_checked : box21932_9_gram49.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram49_run box21932_9_gram49_left_eq box21932_9_gram49_right_eq box21932_9_gram50_checked box21932_9_gram51_checked

def box21932_9_gram43 : Tree 12 := .split 2 0x54324321 2 4 (-75367519101302) box21932_9_gram44 box21932_9_gram49
private theorem box21932_9_gram43_checked : box21932_9_gram43.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram35_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram43_run box21932_9_gram43_left_eq box21932_9_gram43_right_eq box21932_9_gram44_checked box21932_9_gram49_checked

def box21932_9_gram35 : Tree 12 := .split 28 0x7032537182317321502121303210753281327132827182317321213032108132827121303210813282718231213032102130321021303210 2 4 (-85777541549179) box21932_9_gram36 box21932_9_gram43
theorem box21932_9_gram35_checked : box21932_9_gram35.checkToFrom row21932Orientation.signs (fun _ => false) box21932_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box21932_9_gram35_run box21932_9_gram35_left_eq box21932_9_gram35_right_eq box21932_9_gram36_checked box21932_9_gram43_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
