module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27773Box09.Bounds

/-! # Gram checks for row 27773 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27773_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram44_right.bind (run row27773Orientation.signs 2 0x63203210))).map Grid.toRows)
private def box27773_9_gram54_run0 : Option (Grid 12) := box27773_9_gram54_run0Rows.map Grid.ofRows
private theorem box27773_9_gram54_run0_eq : (box27773_9_gram44_right.bind (run row27773Orientation.signs 2 0x63203210)) = box27773_9_gram54_run0 := by decide +kernel

private theorem box27773_9_gram54_run : box27773_9_gram44_right.bind (run row27773Orientation.signs 2 0x63203210) = box27773_9_gram54_run0 :=
  box27773_9_gram54_run0_eq

private def box27773_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram54_run0 0 0 0 5 (140016987361936) false).map Grid.toRows)
private def box27773_9_gram54_left : Option (Grid 12) := box27773_9_gram54_leftRows.map Grid.ofRows
private theorem box27773_9_gram54_left_eq : splitChild? row27773Orientation.signs box27773_9_gram54_run0 0 0 0 5 (140016987361936) false = box27773_9_gram54_left := by decide +kernel

private def box27773_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram54_run0 0 0 0 5 (140016987361936) true).map Grid.toRows)
private def box27773_9_gram54_right : Option (Grid 12) := box27773_9_gram54_rightRows.map Grid.ofRows
private theorem box27773_9_gram54_right_eq : splitChild? row27773Orientation.signs box27773_9_gram54_run0 0 0 0 5 (140016987361936) true = box27773_9_gram54_right := by decide +kernel

private def box27773_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram54_left.bind (run row27773Orientation.signs 5 0x90539540905340515310))).map Grid.toRows)
private def box27773_9_gram55_run0 : Option (Grid 12) := box27773_9_gram55_run0Rows.map Grid.ofRows
private theorem box27773_9_gram55_run0_eq : (box27773_9_gram54_left.bind (run row27773Orientation.signs 5 0x90539540905340515310)) = box27773_9_gram55_run0 := by decide +kernel

private theorem box27773_9_gram55_run : box27773_9_gram54_left.bind (run row27773Orientation.signs 5 0x90539540905340515310) = box27773_9_gram55_run0 :=
  box27773_9_gram55_run0_eq

private def box27773_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram55_run0 0 0 1 2 (72079053406000) false).map Grid.toRows)
private def box27773_9_gram55_left : Option (Grid 12) := box27773_9_gram55_leftRows.map Grid.ofRows
private theorem box27773_9_gram55_left_eq : splitChild? row27773Orientation.signs box27773_9_gram55_run0 0 0 1 2 (72079053406000) false = box27773_9_gram55_left := by decide +kernel

private def box27773_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram55_run0 0 0 1 2 (72079053406000) true).map Grid.toRows)
private def box27773_9_gram55_right : Option (Grid 12) := box27773_9_gram55_rightRows.map Grid.ofRows
private theorem box27773_9_gram55_right_eq : splitChild? row27773Orientation.signs box27773_9_gram55_run0 0 0 1 2 (72079053406000) true = box27773_9_gram55_right := by decide +kernel

private def box27773_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram55_left.bind (run row27773Orientation.signs 13 0x73a8a281a32182a1a721a265a621a2656152a281827152103210))).map Grid.toRows)
private def box27773_9_gram56_run0 : Option (Grid 12) := box27773_9_gram56_run0Rows.map Grid.ofRows
private theorem box27773_9_gram56_run0_eq : (box27773_9_gram55_left.bind (run row27773Orientation.signs 13 0x73a8a281a32182a1a721a265a621a2656152a281827152103210)) = box27773_9_gram56_run0 := by decide +kernel

private theorem box27773_9_gram56_run : box27773_9_gram55_left.bind (run row27773Orientation.signs 13 0x73a8a281a32182a1a721a265a621a2656152a281827152103210) = box27773_9_gram56_run0 :=
  box27773_9_gram56_run0_eq

private def box27773_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram56_run0 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27773_9_gram56_left : Option (Grid 12) := box27773_9_gram56_leftRows.map Grid.ofRows
private theorem box27773_9_gram56_left_eq : splitChild? row27773Orientation.signs box27773_9_gram56_run0 0 0 0 5 (128772778220952) false = box27773_9_gram56_left := by decide +kernel

private def box27773_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram56_run0 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27773_9_gram56_right : Option (Grid 12) := box27773_9_gram56_rightRows.map Grid.ofRows
private theorem box27773_9_gram56_right_eq : splitChild? row27773Orientation.signs box27773_9_gram56_run0 0 0 0 5 (128772778220952) true = box27773_9_gram56_right := by decide +kernel

private def box27773_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram56_left.bind (run row27773Orientation.signs 23 0x53a2a38282a1a28182715240a1757154427375437532713273a8a721a3214350a265715475324251405153105210))).map Grid.toRows)
private def box27773_9_gram57_run0 : Option (Grid 12) := box27773_9_gram57_run0Rows.map Grid.ofRows
private theorem box27773_9_gram57_run0_eq : (box27773_9_gram56_left.bind (run row27773Orientation.signs 23 0x53a2a38282a1a28182715240a1757154427375437532713273a8a721a3214350a265715475324251405153105210)) = box27773_9_gram57_run0 := by decide +kernel

private theorem box27773_9_gram57_run : box27773_9_gram56_left.bind (run row27773Orientation.signs 23 0x53a2a38282a1a28182715240a1757154427375437532713273a8a721a3214350a265715475324251405153105210) = box27773_9_gram57_run0 :=
  box27773_9_gram57_run0_eq

def box27773_9_gram57 : Tree 12 := .close 23 0x53a2a38282a1a28182715240a1757154427375437532713273a8a721a3214350a265715475324251405153105210
private theorem box27773_9_gram57_checked : box27773_9_gram57.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram56_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram57_run (by decide +kernel)

private def box27773_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram56_right.bind (run row27773Orientation.signs 32 0x75a3a382753282a1a781a2818271a321732173a8a175719497549753754375328132713282a1a781a721a3214390954073a8719497539053a2818271a721a32143509540a2657194975390539143753240514350954053105210))).map Grid.toRows)
private def box27773_9_gram58_run0 : Option (Grid 12) := box27773_9_gram58_run0Rows.map Grid.ofRows
private theorem box27773_9_gram58_run0_eq : (box27773_9_gram56_right.bind (run row27773Orientation.signs 32 0x75a3a382753282a1a781a2818271a321732173a8a175719497549753754375328132713282a1a781a721a3214390954073a8719497539053a2818271a721a32143509540a2657194975390539143753240514350954053105210)) = box27773_9_gram58_run0 := by decide +kernel

private def box27773_9_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram58_run0.bind (run row27773Orientation.signs 13 0x75a3a382753282a1a781a2818271a321732173a8a17571949754))).map Grid.toRows)
private def box27773_9_gram58_run32 : Option (Grid 12) := box27773_9_gram58_run32Rows.map Grid.ofRows
private theorem box27773_9_gram58_run32_eq : (box27773_9_gram58_run0.bind (run row27773Orientation.signs 13 0x75a3a382753282a1a781a2818271a321732173a8a17571949754)) = box27773_9_gram58_run32 := by decide +kernel

private theorem box27773_9_gram58_run : box27773_9_gram56_right.bind (run row27773Orientation.signs 45 0x75a3a382753282a1a781a2818271a321732173a8a175719497549753754375328132713282a1a781a721a3214390954073a8719497539053a2818271a721a32143509540a2657194975390539143753240514350954053105210) = box27773_9_gram58_run32 :=
  run_from_eq row27773Orientation.signs 32 13 0x75a3a382753282a1a781a2818271a321732173a8a175719497549753754375328132713282a1a781a721a3214390954073a8719497539053a2818271a721a32143509540a2657194975390539143753240514350954053105210 box27773_9_gram58_run0_eq (box27773_9_gram58_run32_eq)

def box27773_9_gram58 : Tree 12 := .close 45 0x75a3a382753282a1a781a2818271a321732173a8a175719497549753754375328132713282a1a781a721a3214390954073a8719497539053a2818271a721a32143509540a2657194975390539143753240514350954053105210
private theorem box27773_9_gram58_checked : box27773_9_gram58.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram56_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram58_run (by decide +kernel)

def box27773_9_gram56 : Tree 12 := .split 13 0x73a8a281a32182a1a721a265a621a2656152a281827152103210 0 5 (128772778220952) box27773_9_gram57 box27773_9_gram58
private theorem box27773_9_gram56_checked : box27773_9_gram56.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram56_run box27773_9_gram56_left_eq box27773_9_gram56_right_eq box27773_9_gram57_checked box27773_9_gram58_checked

private def box27773_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram55_right.bind (run row27773Orientation.signs 12 0xa281813282a1a265a621a2656152b032a281823152103210))).map Grid.toRows)
private def box27773_9_gram59_run0 : Option (Grid 12) := box27773_9_gram59_run0Rows.map Grid.ofRows
private theorem box27773_9_gram59_run0_eq : (box27773_9_gram55_right.bind (run row27773Orientation.signs 12 0xa281813282a1a265a621a2656152b032a281823152103210)) = box27773_9_gram59_run0 := by decide +kernel

private theorem box27773_9_gram59_run : box27773_9_gram55_right.bind (run row27773Orientation.signs 12 0xa281813282a1a265a621a2656152b032a281823152103210) = box27773_9_gram59_run0 :=
  box27773_9_gram59_run0_eq

private def box27773_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram59_run0 0 0 0 5 (128772778220952) false).map Grid.toRows)
private def box27773_9_gram59_left : Option (Grid 12) := box27773_9_gram59_leftRows.map Grid.ofRows
private theorem box27773_9_gram59_left_eq : splitChild? row27773Orientation.signs box27773_9_gram59_run0 0 0 0 5 (128772778220952) false = box27773_9_gram59_left := by decide +kernel

private def box27773_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram59_run0 0 0 0 5 (128772778220952) true).map Grid.toRows)
private def box27773_9_gram59_right : Option (Grid 12) := box27773_9_gram59_rightRows.map Grid.ofRows
private theorem box27773_9_gram59_right_eq : splitChild? row27773Orientation.signs box27773_9_gram59_run0 0 0 0 5 (128772778220952) true = box27773_9_gram59_right := by decide +kernel

private def box27773_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram59_left.bind (run row27773Orientation.signs 32 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8a721a321719497539053954073a89053a7327532813282a1a281954073a89053813282a1a721a321602191509540a265b2649053615260524251405153105210))).map Grid.toRows)
private def box27773_9_gram60_run0 : Option (Grid 12) := box27773_9_gram60_run0Rows.map Grid.ofRows
private theorem box27773_9_gram60_run0_eq : (box27773_9_gram59_left.bind (run row27773Orientation.signs 32 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8a721a321719497539053954073a89053a7327532813282a1a281954073a89053813282a1a721a321602191509540a265b2649053615260524251405153105210)) = box27773_9_gram60_run0 := by decide +kernel

private def box27773_9_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram60_run0.bind (run row27773Orientation.signs 32 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8))).map Grid.toRows)
private def box27773_9_gram60_run32 : Option (Grid 12) := box27773_9_gram60_run32Rows.map Grid.ofRows
private theorem box27773_9_gram60_run32_eq : (box27773_9_gram60_run0.bind (run row27773Orientation.signs 32 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8)) = box27773_9_gram60_run32 := by decide +kernel

private def box27773_9_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram60_run32.bind (run row27773Orientation.signs 11 0x63b973a8b5a671949753b352a721a621a32173a8b5a6))).map Grid.toRows)
private def box27773_9_gram60_run64 : Option (Grid 12) := box27773_9_gram60_run64Rows.map Grid.ofRows
private theorem box27773_9_gram60_run64_eq : (box27773_9_gram60_run32.bind (run row27773Orientation.signs 11 0x63b973a8b5a671949753b352a721a621a32173a8b5a6)) = box27773_9_gram60_run64 := by decide +kernel

private theorem box27773_9_gram60_run : box27773_9_gram59_left.bind (run row27773Orientation.signs 75 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8a721a321719497539053954073a89053a7327532813282a1a281954073a89053813282a1a721a321602191509540a265b2649053615260524251405153105210) = box27773_9_gram60_run64 :=
  run_from_eq row27773Orientation.signs 32 43 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8a721a321719497539053954073a89053a7327532813282a1a281954073a89053813282a1a721a321602191509540a265b2649053615260524251405153105210 box27773_9_gram60_run0_eq (run_from_eq row27773Orientation.signs 32 11 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8 box27773_9_gram60_run32_eq (box27773_9_gram60_run64_eq))

private def box27773_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram60_run64 0 0 1 2 (80205994496681) false).map Grid.toRows)
private def box27773_9_gram60_left : Option (Grid 12) := box27773_9_gram60_leftRows.map Grid.ofRows
private theorem box27773_9_gram60_left_eq : splitChild? row27773Orientation.signs box27773_9_gram60_run64 0 0 1 2 (80205994496681) false = box27773_9_gram60_left := by decide +kernel

private def box27773_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27773Orientation.signs box27773_9_gram60_run64 0 0 1 2 (80205994496681) true).map Grid.toRows)
private def box27773_9_gram60_right : Option (Grid 12) := box27773_9_gram60_rightRows.map Grid.ofRows
private theorem box27773_9_gram60_right_eq : splitChild? row27773Orientation.signs box27773_9_gram60_run64 0 0 1 2 (80205994496681) true = box27773_9_gram60_right := by decide +kernel

private def box27773_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram60_left.bind (run row27773Orientation.signs 27 0x75a3756373a2a382763282a1a781a281827163b9b376b7a576a5a175a265b7947194b5939753b35263527532a781a721762152103210))).map Grid.toRows)
private def box27773_9_gram61_run0 : Option (Grid 12) := box27773_9_gram61_run0Rows.map Grid.ofRows
private theorem box27773_9_gram61_run0_eq : (box27773_9_gram60_left.bind (run row27773Orientation.signs 27 0x75a3756373a2a382763282a1a781a281827163b9b376b7a576a5a175a265b7947194b5939753b35263527532a781a721762152103210)) = box27773_9_gram61_run0 := by decide +kernel

private theorem box27773_9_gram61_run : box27773_9_gram60_left.bind (run row27773Orientation.signs 27 0x75a3756373a2a382763282a1a781a281827163b9b376b7a576a5a175a265b7947194b5939753b35263527532a781a721762152103210) = box27773_9_gram61_run0 :=
  box27773_9_gram61_run0_eq

def box27773_9_gram61 : Tree 12 := .close 27 0x75a3756373a2a382763282a1a781a281827163b9b376b7a576a5a175a265b7947194b5939753b35263527532a781a721762152103210
private theorem box27773_9_gram61_checked : box27773_9_gram61.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27773_9_gram61_run (by decide +kernel)

private def box27773_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram60_right.bind (run row27773Orientation.signs 5 0x21a8a265823152103210))).map Grid.toRows)
private def box27773_9_gram62_run0 : Option (Grid 12) := box27773_9_gram62_run0Rows.map Grid.ofRows
private theorem box27773_9_gram62_run0_eq : (box27773_9_gram60_right.bind (run row27773Orientation.signs 5 0x21a8a265823152103210)) = box27773_9_gram62_run0 := by decide +kernel

private theorem box27773_9_gram62_run : box27773_9_gram60_right.bind (run row27773Orientation.signs 5 0x21a8a265823152103210) = box27773_9_gram62_run0 :=
  box27773_9_gram62_run0_eq

def box27773_9_gram62 : Tree 12 := .close 5 0x21a8a265823152103210
private theorem box27773_9_gram62_checked : box27773_9_gram62.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram62_run (by decide +kernel)

def box27773_9_gram60 : Tree 12 := .split 75 0x63b973a8b5a671949753b352a721a621a32173a8b5a6719497537532a271a621a32173a8b296a781a2818271a721a3217194975392537532813296509640954073a882a1a2818271a7217194975390537532954073a8a721a321719497539053954073a89053a7327532813282a1a281954073a89053813282a1a721a321602191509540a265b2649053615260524251405153105210 1 2 (80205994496681) box27773_9_gram61 box27773_9_gram62
private theorem box27773_9_gram60_checked : box27773_9_gram60.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram60_run box27773_9_gram60_left_eq box27773_9_gram60_right_eq box27773_9_gram61_checked box27773_9_gram62_checked

private def box27773_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram59_right.bind (run row27773Orientation.signs 32 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296b06592539053b243b342b032b4a04390965096409540b5a6a065b2a3a08390538032a621a421a321602143509540a26590536152605242514051954053105210))).map Grid.toRows)
private def box27773_9_gram63_run0 : Option (Grid 12) := box27773_9_gram63_run0Rows.map Grid.ofRows
private theorem box27773_9_gram63_run0_eq : (box27773_9_gram59_right.bind (run row27773Orientation.signs 32 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296b06592539053b243b342b032b4a04390965096409540b5a6a065b2a3a08390538032a621a421a321602143509540a26590536152605242514051954053105210)) = box27773_9_gram63_run0 := by decide +kernel

private def box27773_9_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram63_run0.bind (run row27773Orientation.signs 24 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296))).map Grid.toRows)
private def box27773_9_gram63_run32 : Option (Grid 12) := box27773_9_gram63_run32Rows.map Grid.ofRows
private theorem box27773_9_gram63_run32_eq : (box27773_9_gram63_run0.bind (run row27773Orientation.signs 24 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296)) = box27773_9_gram63_run32 := by decide +kernel

private theorem box27773_9_gram63_run : box27773_9_gram59_right.bind (run row27773Orientation.signs 56 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296b06592539053b243b342b032b4a04390965096409540b5a6a065b2a3a08390538032a621a421a321602143509540a26590536152605242514051954053105210) = box27773_9_gram63_run32 :=
  run_from_eq row27773Orientation.signs 32 24 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296b06592539053b243b342b032b4a04390965096409540b5a6a065b2a3a08390538032a621a421a321602143509540a26590536152605242514051954053105210 box27773_9_gram63_run0_eq (box27773_9_gram63_run32_eq)

def box27773_9_gram63 : Tree 12 := .close 56 0xb463645353626352b342b4324251b4902150b34063b952b6b265b065b054b593b243b3424231b490439096509640b296b06592539053b243b342b032b4a04390965096409540b5a6a065b2a3a08390538032a621a421a321602143509540a26590536152605242514051954053105210
private theorem box27773_9_gram63_checked : box27773_9_gram63.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram63_run (by decide +kernel)

def box27773_9_gram59 : Tree 12 := .split 12 0xa281813282a1a265a621a2656152b032a281823152103210 0 5 (128772778220952) box27773_9_gram60 box27773_9_gram63
private theorem box27773_9_gram59_checked : box27773_9_gram59.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram59_run box27773_9_gram59_left_eq box27773_9_gram59_right_eq box27773_9_gram60_checked box27773_9_gram63_checked

def box27773_9_gram55 : Tree 12 := .split 5 0x90539540905340515310 1 2 (72079053406000) box27773_9_gram56 box27773_9_gram59
private theorem box27773_9_gram55_checked : box27773_9_gram55.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27773_9_gram55_run box27773_9_gram55_left_eq box27773_9_gram55_right_eq box27773_9_gram56_checked box27773_9_gram59_checked

private def box27773_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram54_right.bind (run row27773Orientation.signs 32 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310))).map Grid.toRows)
private def box27773_9_gram64_run0 : Option (Grid 12) := box27773_9_gram64_run0Rows.map Grid.ofRows
private theorem box27773_9_gram64_run0_eq : (box27773_9_gram54_right.bind (run row27773Orientation.signs 32 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310)) = box27773_9_gram64_run0 := by decide +kernel

private def box27773_9_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram64_run0.bind (run row27773Orientation.signs 32 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031))).map Grid.toRows)
private def box27773_9_gram64_run32 : Option (Grid 12) := box27773_9_gram64_run32Rows.map Grid.ofRows
private theorem box27773_9_gram64_run32_eq : (box27773_9_gram64_run0.bind (run row27773Orientation.signs 32 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031)) = box27773_9_gram64_run32 := by decide +kernel

private def box27773_9_gram64_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27773_9_gram64_run32.bind (run row27773Orientation.signs 24 0x905440939053435190515341539043909540431050949053405153414031439095405310431050949053405153414031))).map Grid.toRows)
private def box27773_9_gram64_run64 : Option (Grid 12) := box27773_9_gram64_run64Rows.map Grid.ofRows
private theorem box27773_9_gram64_run64_eq : (box27773_9_gram64_run32.bind (run row27773Orientation.signs 24 0x905440939053435190515341539043909540431050949053405153414031439095405310431050949053405153414031)) = box27773_9_gram64_run64 := by decide +kernel

private theorem box27773_9_gram64_run : box27773_9_gram54_right.bind (run row27773Orientation.signs 88 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310) = box27773_9_gram64_run64 :=
  run_from_eq row27773Orientation.signs 32 56 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310 box27773_9_gram64_run0_eq (run_from_eq row27773Orientation.signs 32 24 0x90544093905343519051534153904390954043105094905340515341403143909540531043105094905340515341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031 box27773_9_gram64_run32_eq (box27773_9_gram64_run64_eq))

def box27773_9_gram64 : Tree 12 := .close 88 0x9054409390534351905153415390439095404310509490534051534140314390954053104310509490534051534140314390954053104310509490535341403143909540531043105094905353414031439095405310431050949053534140314390954053104310509490535341403143909540531043105094905353414031439095404310509490535341403143909540431050949053534140314390954090434390431090534051435095405310
private theorem box27773_9_gram64_checked : box27773_9_gram64.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box27773_9_gram64_run (by decide +kernel)

def box27773_9_gram54 : Tree 12 := .split 2 0x63203210 0 5 (140016987361936) box27773_9_gram55 box27773_9_gram64
theorem box27773_9_gram54_checked : box27773_9_gram54.checkToFrom row27773Orientation.signs (fun _ => false) box27773_9_gram44_right = true :=
  Tree.checkToFrom_split_eq box27773_9_gram54_run box27773_9_gram54_left_eq box27773_9_gram54_right_eq box27773_9_gram55_checked box27773_9_gram64_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
