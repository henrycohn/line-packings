module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1299

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51960 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (5, 0x64eae0104bbc0c8f24b64eae0104bbc0c8f0a964d42201d441a1770a964d42201d441a17724b10275229d13dd89f7b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51961 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51962 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 3, 0, 5, 2, 0, 1] 8 255 w = true :=
  ⟨unpackHints 5 15 76 [
      (1, 0x64d42201d441a167242)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51963 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51964 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51965 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 3, 0, 5, 2, 0, 1] 5 29 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51966 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51967 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51968 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51969 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 3, 0, 3, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51970 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51971 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 0, 3, 0, 5, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51972 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackHints 5 15 76 [
      (31, 0x63ad4010d19284845df742cc010d3a284853c0b4dc62019040954c6fbb4dc62019040954c6fc61275758095c0c29b1e64dc6202d040954c72a921b5858455b8c026ed921b5858455b8c026ec921b5858455b8c026f0921b5858455b8c026ef921b5858455b8c026ee341cc10256511140fd6921b5858455b8c02ca0921b5858455b8c02c9f64dc6202d040954c72563ad4010d1928484646742cc010d3a28485434624809baaa11a174845bc1b4448c57a840e89a624809baaa11a17484162480b3a6a11a1547b6941b6450c57a840e967a29f7448456c0c069e40088c758ca4d612b43e83a462019440956e13d756062019240956d553756062019240956d55489275658095b8c2970a89275658095b8c2970b624809baaa11a174e1e1480442a86732d13e9f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51973 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51974 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (3, 0x449b5858455b8c024bf74ecc010d1a2848464e85db4448c57a840e89b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51975 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51976 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackHints 5 15 76 [
      (65, 0x201c964ecb19e346e44bc004ab92253267df5bb4542a21e401a4ddfbd72480ac2ea11a4d57ba6128a00a177a0d277fc3220e1025661154523393510ad8a033963f87373206202d240954d462341cc10256511140fd734248009d7a288cdae664dc6202d040954c71163a76010d1a28485014742ac010d3b28485f8972480ac2ea11a4d57bb008d0611524bad5781072480ac2ea11a4d57b472480b42aa11a4d567fa3d126dca034163f87910115628933ddd0f86583a462019440956e13c756062019240956d55072480ac2ea11a4d574a008ce512904b2d376f772480ac2ea11a4d57401014f322512b697746a0088e3428c4de4bc4f943c4abd22023267562443c4abd22023267567d3220e1025661154523443c4aa5a202326757b873206202d240954d46033a1200997a208a8fd443c4aa5a202326757be64dc6202d040954c70f63a76010d1a2848470c742ac010d3b2848555143c4abd22023267562743c4abd22023267568172480ac2ea11a4d576772480b42aa11a4d562643c4aa5a202326757b743c4aa5a202326757bd43c4aa5a20232675746756062019240956d55272480ac2ea11a4d57589a480abaea11a0d4e2710155232133ddc9f84585c04ab92253267df6db3a062019240954d4831410a302d4611d3bd210408a30aeca224f5af31490a30216611d5c1530408a30a4cb228f60911410a302d4611d3bd22b12325500f6a046481e1490a30216611d5c15543c4aa5a20232675d7272480ac2ea11a4d5d7f0584a71268a3227df2572480ac2ea11a4d5d800584a71268a3227df24992345580f6a04650cb992345580f6a04650cc72480ac2ea11a4d5d120584a71268a3227df9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51977 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x72480b42aa11a4d586b64eae0104bbc0c8f2479d804ab12683963723f9a480b3aaa11a0d498872480b42aa11a4d58719a480b3aaa11a0d4a0664eae0104bbc0c8f0ab85c04ab92253267df6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51978 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51979 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackHints 5 15 76 [
      (18, 0xb4542a21e401a4ddfa24b080b3a6a11a15486f9b2ae0104bbc0c8f09b4b0809baaa11a1747f371002b326642a91f80075a062019240954d4854b0809baaa11a174d89b8804a2a267326976f14b0809baaa11a174d8b052ef128d12b51270fa246f25500f6a0464806246f25500f6a04648074b0809baaa11a174e0f056ef3484d2c50af3744b0809baaa11a174db94b0809baaa11a174dbba9804b3a6253229c6eda9804b3a6253229c6ec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51980 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51981 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51982 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (8, 0x8aa8c01053b38c8e3eb9bacc010d1a284846bd8aa8c01053b38c8e46e742a62019240956c72b742a62019240956d040b3a662019040954c5e324e35658095b8c2935c74a062019440956e121)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51983 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 3, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51984 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 3, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackHints 5 15 76 [
      (25, 0x8aa8c01053b38c8e3bb9bacc010d1a284846be89180b2a8e30912c85524d357580b6c0c2e4ab89180b2a8e30912c8566c8d0ad96023923f35f900c440aee62a914d2c89180b2a8e30912cf4b25e325500f6a046480589180b2a8e30912cf498aa8c01053b38c8e448455b3858455b8c018da455b3858455b8c018d989180b2a8e30912c85755df5448456c0c064a992142b42a4019cda6c3bc1c6922840094d6898742a62019240956d0aab3a662019040954c64d25e33650095b8c2932825e33650095b8c2932925e33650095b8c2932a800c440a4e62a97473289180b2a8e30912cf44a008650a4c72217c5b6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51985 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51986 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 7, 3, 0, 3, 0, 5, 2, 0, 1] 11 2047 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51987 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 5, 2, 0, 1] 11 382 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51988 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 5, 2, 0, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51989 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51990 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51991 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51992 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51993 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51994 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51995 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51996 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51997 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51998 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51999 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 3, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1299
