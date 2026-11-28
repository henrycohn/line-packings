module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17463Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17463 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17463_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17463Pattern row17463Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box17463_8_start : Option (Grid 12) := box17463_8_startRows.map Grid.ofRows
private theorem box17463_8_start_eq : (some (angleStart row17463Pattern row17463Cuts (208590549928640, 208959985835573))) = box17463_8_start := by decide +kernel

private def box17463_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_start.bind (run row17463Orientation.signs 9 0x64bab6a4b67464bab674b943439164bab674))).map Grid.toRows)
private def box17463_8_gram0_run0 : Option (Grid 12) := box17463_8_gram0_run0Rows.map Grid.ofRows
private theorem box17463_8_gram0_run0_eq : (box17463_8_start.bind (run row17463Orientation.signs 9 0x64bab6a4b67464bab674b943439164bab674)) = box17463_8_gram0_run0 := by decide +kernel

private theorem box17463_8_gram0_run : box17463_8_start.bind (run row17463Orientation.signs 9 0x64bab6a4b67464bab674b943439164bab674) = box17463_8_gram0_run0 :=
  box17463_8_gram0_run0_eq

private def box17463_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram0_run0 0 0 7 10 (-142247734582202) false).map Grid.toRows)
private def box17463_8_gram0_left : Option (Grid 12) := box17463_8_gram0_leftRows.map Grid.ofRows
private theorem box17463_8_gram0_left_eq : splitChild? row17463Orientation.signs box17463_8_gram0_run0 0 0 7 10 (-142247734582202) false = box17463_8_gram0_left := by decide +kernel

private def box17463_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram0_run0 0 0 7 10 (-142247734582202) true).map Grid.toRows)
private def box17463_8_gram0_right : Option (Grid 12) := box17463_8_gram0_rightRows.map Grid.ofRows
private theorem box17463_8_gram0_right_eq : splitChild? row17463Orientation.signs box17463_8_gram0_run0 0 0 7 10 (-142247734582202) true = box17463_8_gram0_right := by decide +kernel

private theorem box17463_8_gram1_run : box17463_8_gram0_left.bind (run row17463Orientation.signs 0 0x0) = box17463_8_gram0_left :=
  run_from_zero row17463Orientation.signs 0 box17463_8_gram0_left

private def box17463_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram0_left 0 0 7 10 (-175603860208888) false).map Grid.toRows)
private def box17463_8_gram1_left : Option (Grid 12) := box17463_8_gram1_leftRows.map Grid.ofRows
private theorem box17463_8_gram1_left_eq : splitChild? row17463Orientation.signs box17463_8_gram0_left 0 0 7 10 (-175603860208888) false = box17463_8_gram1_left := by decide +kernel

private def box17463_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram0_left 0 0 7 10 (-175603860208888) true).map Grid.toRows)
private def box17463_8_gram1_right : Option (Grid 12) := box17463_8_gram1_rightRows.map Grid.ofRows
private theorem box17463_8_gram1_right_eq : splitChild? row17463Orientation.signs box17463_8_gram0_left 0 0 7 10 (-175603860208888) true = box17463_8_gram1_right := by decide +kernel

private def box17463_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram1_left.bind (run row17463Orientation.signs 10 0xb674213064bab674a964328064ba74bab6a7b276))).map Grid.toRows)
private def box17463_8_gram2_run0 : Option (Grid 12) := box17463_8_gram2_run0Rows.map Grid.ofRows
private theorem box17463_8_gram2_run0_eq : (box17463_8_gram1_left.bind (run row17463Orientation.signs 10 0xb674213064bab674a964328064ba74bab6a7b276)) = box17463_8_gram2_run0 := by decide +kernel

private theorem box17463_8_gram2_run : box17463_8_gram1_left.bind (run row17463Orientation.signs 10 0xb674213064bab674a964328064ba74bab6a7b276) = box17463_8_gram2_run0 :=
  box17463_8_gram2_run0_eq

private def box17463_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram2_run0 0 0 7 10 (-192281923022231) false).map Grid.toRows)
private def box17463_8_gram2_left : Option (Grid 12) := box17463_8_gram2_leftRows.map Grid.ofRows
private theorem box17463_8_gram2_left_eq : splitChild? row17463Orientation.signs box17463_8_gram2_run0 0 0 7 10 (-192281923022231) false = box17463_8_gram2_left := by decide +kernel

private def box17463_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17463Orientation.signs box17463_8_gram2_run0 0 0 7 10 (-192281923022231) true).map Grid.toRows)
private def box17463_8_gram2_right : Option (Grid 12) := box17463_8_gram2_rightRows.map Grid.ofRows
private theorem box17463_8_gram2_right_eq : splitChild? row17463Orientation.signs box17463_8_gram2_run0 0 0 7 10 (-192281923022231) true = box17463_8_gram2_right := by decide +kernel

private def box17463_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram2_left.bind (run row17463Orientation.signs 32 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b56275622130432097a6a985a96498a265a2324140312130432064ba86b792a68795a98598746574a96487b284b2b6a23241403174ba64ba42bab9a7b6a7b2a7a276))).map Grid.toRows)
private def box17463_8_gram3_run0 : Option (Grid 12) := box17463_8_gram3_run0Rows.map Grid.ofRows
private theorem box17463_8_gram3_run0_eq : (box17463_8_gram2_left.bind (run row17463Orientation.signs 32 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b56275622130432097a6a985a96498a265a2324140312130432064ba86b792a68795a98598746574a96487b284b2b6a23241403174ba64ba42bab9a7b6a7b2a7a276)) = box17463_8_gram3_run0 := by decide +kernel

private def box17463_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram3_run0.bind (run row17463Orientation.signs 32 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b562))).map Grid.toRows)
private def box17463_8_gram3_run32 : Option (Grid 12) := box17463_8_gram3_run32Rows.map Grid.ofRows
private theorem box17463_8_gram3_run32_eq : (box17463_8_gram3_run0.bind (run row17463Orientation.signs 32 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b562)) = box17463_8_gram3_run32 := by decide +kernel

private def box17463_8_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram3_run32.bind (run row17463Orientation.signs 9 0x312021b932a992b8b29892a682a6b286a286))).map Grid.toRows)
private def box17463_8_gram3_run64 : Option (Grid 12) := box17463_8_gram3_run64Rows.map Grid.ofRows
private theorem box17463_8_gram3_run64_eq : (box17463_8_gram3_run32.bind (run row17463Orientation.signs 9 0x312021b932a992b8b29892a682a6b286a286)) = box17463_8_gram3_run64 := by decide +kernel

private theorem box17463_8_gram3_run : box17463_8_gram2_left.bind (run row17463Orientation.signs 73 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b56275622130432097a6a985a96498a265a2324140312130432064ba86b792a68795a98598746574a96487b284b2b6a23241403174ba64ba42bab9a7b6a7b2a7a276) = box17463_8_gram3_run64 :=
  run_from_eq row17463Orientation.signs 32 41 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b56275622130432097a6a985a96498a265a2324140312130432064ba86b792a68795a98598746574a96487b284b2b6a23241403174ba64ba42bab9a7b6a7b2a7a276 box17463_8_gram3_run0_eq (run_from_eq row17463Orientation.signs 32 9 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b562 box17463_8_gram3_run32_eq (box17463_8_gram3_run64_eq))

def box17463_8_gram3 : Tree 12 := .close 73 0x312021b932a992b8b29892a682a6b286a28686958295a985a8b498b4b974a964914386a265a284929482a38298424321321021b984b782b7b29797a692a6a39692a58795b985a985a5b4b974b5749143b56275622130432097a6a985a96498a265a2324140312130432064ba86b792a68795a98598746574a96487b284b2b6a23241403174ba64ba42bab9a7b6a7b2a7a276
private theorem box17463_8_gram3_checked : box17463_8_gram3.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box17463_8_gram3_run (by decide +kernel)

private def box17463_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram2_right.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795a985a5b4a96498a2b5a265a27562324164ba97a692a6a98598b4a5b4b9749874b5746574b964a96487b284b2b6a2b5a265a274ba64ba42bab9a7b6a7b2a7a276))).map Grid.toRows)
private def box17463_8_gram4_run0 : Option (Grid 12) := box17463_8_gram4_run0Rows.map Grid.ofRows
private theorem box17463_8_gram4_run0_eq : (box17463_8_gram2_right.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795a985a5b4a96498a2b5a265a27562324164ba97a692a6a98598b4a5b4b9749874b5746574b964a96487b284b2b6a2b5a265a274ba64ba42bab9a7b6a7b2a7a276)) = box17463_8_gram4_run0 := by decide +kernel

private def box17463_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram4_run0.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795))).map Grid.toRows)
private def box17463_8_gram4_run32 : Option (Grid 12) := box17463_8_gram4_run32Rows.map Grid.ofRows
private theorem box17463_8_gram4_run32_eq : (box17463_8_gram4_run0.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795)) = box17463_8_gram4_run32 := by decide +kernel

private def box17463_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram4_run32.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985))).map Grid.toRows)
private def box17463_8_gram4_run64 : Option (Grid 12) := box17463_8_gram4_run64Rows.map Grid.ofRows
private theorem box17463_8_gram4_run64_eq : (box17463_8_gram4_run32.bind (run row17463Orientation.signs 32 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985)) = box17463_8_gram4_run64 := by decide +kernel

private def box17463_8_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram4_run64.bind (run row17463Orientation.signs 23 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795))).map Grid.toRows)
private def box17463_8_gram4_run96 : Option (Grid 12) := box17463_8_gram4_run96Rows.map Grid.ofRows
private theorem box17463_8_gram4_run96_eq : (box17463_8_gram4_run64.bind (run row17463Orientation.signs 23 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795)) = box17463_8_gram4_run96 := by decide +kernel

private theorem box17463_8_gram4_run : box17463_8_gram2_right.bind (run row17463Orientation.signs 119 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795a985a5b4a96498a2b5a265a27562324164ba97a692a6a98598b4a5b4b9749874b5746574b964a96487b284b2b6a2b5a265a274ba64ba42bab9a7b6a7b2a7a276) = box17463_8_gram4_run96 :=
  run_from_eq row17463Orientation.signs 32 87 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795a985a5b4a96498a2b5a265a27562324164ba97a692a6a98598b4a5b4b9749874b5746574b964a96487b284b2b6a2b5a265a274ba64ba42bab9a7b6a7b2a7a276 box17463_8_gram4_run0_eq (run_from_eq row17463Orientation.signs 32 55 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795 box17463_8_gram4_run32_eq (run_from_eq row17463Orientation.signs 32 23 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985 box17463_8_gram4_run64_eq (box17463_8_gram4_run96_eq)))

def box17463_8_gram4 : Tree 12 := .close 119 0xb61061b9b096b69461946094917491b390b3b983b382b031b32121307120321021a8a8b782b7b097b98797a68795a9859485a5b4b1a47094b96490839143a8b287b298a280a2b982b582b382a18275628032a041403143212130321021a884b782b78497409797a692a68795a985987594758475a5b4a964b064a8b287b2b5a265a275622130321021a8a8b782b7409797a68795a9859475a5b4a8b287b2a1b2b5a265a27562213082b797a68795a985a5b4a96498a2b5a265a27562324164ba97a692a6a98598b4a5b4b9749874b5746574b964a96487b284b2b6a2b5a265a274ba64ba42bab9a7b6a7b2a7a276
private theorem box17463_8_gram4_checked : box17463_8_gram4.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box17463_8_gram4_run (by decide +kernel)

def box17463_8_gram2 : Tree 12 := .split 10 0xb674213064bab674a964328064ba74bab6a7b276 7 10 (-192281923022231) box17463_8_gram3 box17463_8_gram4
private theorem box17463_8_gram2_checked : box17463_8_gram2.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box17463_8_gram2_run box17463_8_gram2_left_eq box17463_8_gram2_right_eq box17463_8_gram3_checked box17463_8_gram4_checked

private def box17463_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram1_right.bind (run row17463Orientation.signs 32 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7a7b6b27682a5a5b4b6a46574a964a8b287b2b6a2b5a275624031213064bab276b6a46574b6a264bab276b6a4b6a265a2321074ba64ba21a8b6a7b2a7b2a6a276))).map Grid.toRows)
private def box17463_8_gram5_run0 : Option (Grid 12) := box17463_8_gram5_run0Rows.map Grid.ofRows
private theorem box17463_8_gram5_run0_eq : (box17463_8_gram1_right.bind (run row17463Orientation.signs 32 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7a7b6b27682a5a5b4b6a46574a964a8b287b2b6a2b5a275624031213064bab276b6a46574b6a264bab276b6a4b6a265a2321074ba64ba21a8b6a7b2a7b2a6a276)) = box17463_8_gram5_run0 := by decide +kernel

private def box17463_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram5_run0.bind (run row17463Orientation.signs 32 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7))).map Grid.toRows)
private def box17463_8_gram5_run32 : Option (Grid 12) := box17463_8_gram5_run32Rows.map Grid.ofRows
private theorem box17463_8_gram5_run32_eq : (box17463_8_gram5_run0.bind (run row17463Orientation.signs 32 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7)) = box17463_8_gram5_run32 := by decide +kernel

private def box17463_8_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram5_run32.bind (run row17463Orientation.signs 14 0x108381b280a281328032a041403121304320321021a882b7409797a6))).map Grid.toRows)
private def box17463_8_gram5_run64 : Option (Grid 12) := box17463_8_gram5_run64Rows.map Grid.ofRows
private theorem box17463_8_gram5_run64_eq : (box17463_8_gram5_run32.bind (run row17463Orientation.signs 14 0x108381b280a281328032a041403121304320321021a882b7409797a6)) = box17463_8_gram5_run64 := by decide +kernel

private theorem box17463_8_gram5_run : box17463_8_gram1_right.bind (run row17463Orientation.signs 78 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7a7b6b27682a5a5b4b6a46574a964a8b287b2b6a2b5a275624031213064bab276b6a46574b6a264bab276b6a4b6a265a2321074ba64ba21a8b6a7b2a7b2a6a276) = box17463_8_gram5_run64 :=
  run_from_eq row17463Orientation.signs 32 46 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7a7b6b27682a5a5b4b6a46574a964a8b287b2b6a2b5a275624031213064bab276b6a46574b6a264bab276b6a4b6a265a2321074ba64ba21a8b6a7b2a7b2a6a276 box17463_8_gram5_run0_eq (run_from_eq row17463Orientation.signs 32 14 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7 box17463_8_gram5_run32_eq (box17463_8_gram5_run64_eq))

def box17463_8_gram5 : Tree 12 := .close 78 0x108381b280a281328032a041403121304320321021a882b7409797a6b2768795a9859475b6a4a8b2a1827562403121304320321074ba64ba42ba21a8a7b697a6b276a27682a5a985a5b4b6a46574a8b2b6a2b5a2756274ba64ba98a7a7b6b27682a5a5b4b6a46574a964a8b287b2b6a2b5a275624031213064bab276b6a46574b6a264bab276b6a4b6a265a2321074ba64ba21a8b6a7b2a7b2a6a276
private theorem box17463_8_gram5_checked : box17463_8_gram5.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box17463_8_gram5_run (by decide +kernel)

def box17463_8_gram1 : Tree 12 := .split 0 0x0 7 10 (-175603860208888) box17463_8_gram2 box17463_8_gram5
private theorem box17463_8_gram1_checked : box17463_8_gram1.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box17463_8_gram1_run box17463_8_gram1_left_eq box17463_8_gram1_right_eq box17463_8_gram2_checked box17463_8_gram5_checked

private def box17463_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17463_8_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4))).map Grid.toRows)
private def box17463_8_gram6_run0 : Option (Grid 12) := box17463_8_gram6_run0Rows.map Grid.ofRows
private theorem box17463_8_gram6_run0_eq : (box17463_8_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4)) = box17463_8_gram6_run0 := by decide +kernel

private theorem box17463_8_gram6_run : box17463_8_gram0_right.bind (run row17463Orientation.signs 6 0xba76b6a464bab6a7a7b6b6a4) = box17463_8_gram6_run0 :=
  box17463_8_gram6_run0_eq

def box17463_8_gram6 : Tree 12 := .close 6 0xba76b6a464bab6a7a7b6b6a4
private theorem box17463_8_gram6_checked : box17463_8_gram6.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_gram0_right = true :=
  Tree.checkToFrom_close_eq box17463_8_gram6_run (by decide +kernel)

def box17463_8_gram0 : Tree 12 := .split 9 0x64bab6a4b67464bab674b943439164bab674 7 10 (-142247734582202) box17463_8_gram1 box17463_8_gram6
private theorem box17463_8_gram0_checked : box17463_8_gram0.checkToFrom row17463Orientation.signs (fun _ => false) box17463_8_start = true :=
  Tree.checkToFrom_split_eq box17463_8_gram0_run box17463_8_gram0_left_eq box17463_8_gram0_right_eq box17463_8_gram1_checked box17463_8_gram6_checked

def box17463_8 : CoherenceTree 12 := .box box17463_8_gram0

theorem box17463_8_checked : box17463_8.withAngles row17463Pattern row17463Orientation.signs row17463Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17463Pattern) (s := row17463Orientation.signs) (cuts := row17463Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box17463_8_gram0)
    box17463_8_start_eq box17463_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
