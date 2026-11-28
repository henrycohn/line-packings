module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0270

private def images : List Nat := [
  0xa703112e629448cd804b8c22314074c4682480638c29c10a01a0e20a6c5200242886931d0921ed808ab30006111d053133231c0548c24464a8bd022b4c030050711125b040321448498e2018e8197240880731428c906100ce821b25118e9900650910018447414c4c800231c65c1022312074c4682c067105062912009043414c74e50735062a840611537013030804608ce52213100883320b7488a88193119c92004a61a69740048094c3224e2004c7192b848047094c32251011868384892c80131c6526124918074c4682d5093d022b4c05912074c46835c40257338db0100c462a0e9222448193119cb008c851233639840263219dea23153701303088a945804b8c2249516012e308c01118e4ae7054991408af30212435c22acc04494f808ad300402190a6be126112074c4682c0448191119cb9214f808ad301c44820c11a4b8914064c4672580208ce5221330044639499c08c749408a0460118e30a70428c0111d062e48011cc50a3241a4a8890f019a50090622a0e64984501d311a0944e0d708ab30110935c22acc0911406444672406141c49a58a30044639498ce70435c22acc001a022390a64c40311487325084dcd418aa10010435c22acc010086429cd848403110e62a13921e2834065940450191119c9000823314874580209523220f5464f408ad300c2021f2515b0245536012e30980219d31220b93d0d808ab301c021a0c1224b0185071249628ce830809a8480120c509d2418403220e22a4d000867304882c02818887315200a0821a4a63804645427c9061008c8a8ef92040229e83b650200487a9a78cc801218654dd0930808a54f38c04648ce1220b011d3130c85466a1022d49de540804919ed82c8c9a5c05c0c2610028cde74ac0474cc26c10a9b0808a54f38d420123249ded1008a419ed9400254886625d001a13209cc52102011f289dab200ce60a32520c023a026c90a408047c0ed9ac80129864cdd01008c519f244040229066ca0e009522192c7400464c4e520d0928408b5277940244886531d0920408b54779544009f369e292004851a3363a4a1022861de54080481a4d72c80339829c548510028b1e79a440229069360e,
  0x4349027c54c64440239065cc805a66e19e2c53271408af3004a021f1334b31200a9c48c3bc0411a504356e00890919cb6a0404466a79d84101517a2656980411a0e435730088e819895c9848cdc04acc254c026bcc82c613019ed120ab94402534c82bc02928868a58e9c402534c82bc04649428bd06100cf8a1a59aa2f40953011870408c509d241a287cd423b080021f1508ec2008a8cd804b8c2011d030a6d42802341c49258a8aa6f408ad3000a8bd022b4c004402534c82bc806464a3bd02]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10800 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 6, 4, 1, 0, 1, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (57, 0x5d8281ad3f21761c8675108a91cf00207a1760a85f5140c69450bb0e82fa8f04d0780b29c616538e2fa8e4594ef8a91c914ce782432740081c89a1cf12193824327c44e2a852a3d10d7561842542ec1e0788f10ed3be14a8f035510860c10023df21261a824c340453ed0bb0721262142951c8498740930e4114df81c9bd834c0b0726fc0d30401664e82273c01a39203473c068e80187f2023aac03471c068e680103f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10801 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 6, 4, 1, 0, 1, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10802 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 4, 1, 0, 1, 0, 2, 0, 1] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x9151011a9af22185a2ca6e8594e90b29d812171843300048589904eff1dd5d23baba0828910eeb6d1dd6d83f9d907f4ca8ee8131fcec43f9e3c7f4c70fe9bd1dd07a3c9e3c3abd88eeb271dd63a38621c6c6eb82273e01a3880620c41139780d1c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10803 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 1, 0, 1, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10804 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10805 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10806 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10807 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10808 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10809 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 1, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10810 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 1, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10811 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 1, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10812 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10813 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10814 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10815 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 2, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10816 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10817 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10818 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10819 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x9858212ccd62616064b33509858292ccd5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10820 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10821 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x15a4762a608052b438a01d193b29c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10822 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10823 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x1717823058f05f2bb4b8bc195960a2d252e5862b0b494796928e2c315458606ca01ec93b2c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10824 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0xcb33998a5ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10825 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10826 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x12c48e2517ef498edc6b4c50f8d879d12d7421dc06b4c4d20dc6241b8a421dbe8fa7bd1b49822aa633bbb10843b90d6995a26ce34328bc843b88eeec31ad32a3d8c2a821f89004062087e14010167b1a710041b2008353d8c2c7e23c8d66c69acd8e3e27ec7b1a74f639c1b08213607aa782064eeec39acdd1359ba06b370ce904b1ce8ff38631e70c638de70c9acdcf3610006b3738d18d499b2b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10827 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (81, 0x2d17354a2d8ea95abd61368aeae204a2d86a95b0d7371027985e57bae4744ab13cbe8a7986348371a906e2d3cbe823e9f15b59928aa990eeeb92797d94c317a74bd790ca26a797d83bbae09862f944967aaca485125a0ab2919449672892cd57a2d6af45a952b38ad17364f30ae9e6165672682a56883a254cad29615a52eab4a5c5694ae9e5f31613682bc5a15683d6af16815a0f52ac1da5583b2a6977d4d2f0a9a5e04a2d8ca697794d2ee2a56a1534bb4a40fc4d81d01e03cd3bbae29e5f3d3cbea2618bc3a40eaa28308e18949c312850a53a9e5f38d83e4a797d34e656a66ca613496c2618bb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10828 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10829 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x5f52fa945fad263ae2003ee4007daab0719560e2af20835e40fe945fb97903e1ec727)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10830 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10831 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x6d5360d0adddb54d7b429d269badad375b1b54ccb429d13c0798d8733935068a6a0d06b96e8d5a45dab48d3569194d2580d3458da68b13569316ad26ad5a4d198617b42b7c66185ad0a7619861734dd69661858d0a75cf040c330ca266192ccb43b99c46cb30c9e65988ecb31218b592b16b2464d992c9b3218ebfe316b2362d6e8c5adc98549830519b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10832 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 2, 0, 2, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10833 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10834 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10835 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x73d260e4adc9c95ba38c3a3706080c9b439bf23b37729c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10836 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (29, 0x3f4c2e7e985efd30b1fa616be9d697cd6f8f9a75df34ec34cee0792654f24cada677234cedf699dc4f67619ecec43d545e792628f24c4de2d87bbdb8a77b718ecb38dd5498316a6374a5aed0a7bc9866a92cb05)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10837 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (2, 0x200d6cbf8b4a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10838 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x13dc01e758434e2e799b5c2d35b84e657d54c2dbc97db792dbeaa55709c1ae147659af28ab2a4eaaf494dbf929b8123631a412c0c34c338fadc31d1bbe36b70462b398bdc230890622982bc4ac8088e0aec9b201bf20c43f4988698370bab0a10afcbc9339792674f24cdde499c3da2057d530cecb3920d709b1676078c21ed09e1e09a2c40f2a5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10839 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0270
