module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0792

private def images : List Nat := [
  0x51c81367101965121d3200d55b2224428a2026e3326e409b0a80cb2c5c8136b301965928807c282331300114811aaf648d473170980891d0ce990028ad0d041447d662434e0618519508872c747a6126156600e914be4c2acc079995200535a2060090e61254544cc74c402552a8a84881006ab5d35008c408d48ba70121c401aad5ccc0122ac2424a7a98404654119c9a1993200515a1cc0114e30a92441867548014d68840045204693d9450910200d26bab0121c401a6b652aa201f0908cc4cd4403eb011989121d5300936aa005100f84846625f0409b5980cb2bd440465411989839026d66032cb57204d9c40659448854c024daa7c14403eb211989541027caa0334b05100f9504662550409f5980cd281c81367101965]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31680 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (94, 0x98603930c061e12403c24847848f8f09231e124a3c24909860f0f08e21e11ca3c2384d063d180c7710199c1c66b820659840cd90633121032542066c0319820819640c66302064c03198a08192e0c660c986148f09371e12683c24d87849a8d08e81e12823c23c8784a00f093b1e12785c2348080048f09181e122a3c245c7848b0d08d41612181c665440642880cc31019a01c66b438ccb040cb70819340c66202064c8319810200043c24504064387199010190c20331038cd1871991081936040014a002c930bff2617fc4c30508095b8f09081e120a3c241c784830d08ca1615441c664840641880cc110199a1c66a838cc9840cae0819241033302066b83198508192210332c18cc0010000)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31681 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (62, 0xe05553b08e86e3eb0e4268960b4e242a2e464740b05aad21516271f5148576a8ce490e0552a42998464e140cdf5578d331c0aa94640088c865db8faba323875e347ab05a6da99bda42a200e6fc48c86cd191d0af1a4756572c90a87839befa32011645bc290ad9439bf0a3273c066fa8c06a150857c242a254643648c8e7d085212f1a4c582d54b05aa55979ea42a2f485442a173a519008271f504e3e9e90adfd1939da339234215f8786a5ce05521c0aa3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31682 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31683 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31684 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (10, 0x138fa6bf0a1d582d591428721913b271f4e823ff0702a99f850d3c0ab9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31685 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 6 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31686 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31687 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 0, 3, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (31, 0x144239e884785108ef1012a34423628846d5108db9c151a2031cc40638d108c2a211a62031d04063c88094da2117b44232670559c908ee9611f524230e484624908d6961233242356604ab4b08f792118124230648468460c76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31688 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 0, 3, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31689 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 3, 5, 2, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31690 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 3, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31691 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31692 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31693 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31694 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 1, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31695 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 3, 5, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31696 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 3, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31697 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31698 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31699 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31700 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31701 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31702 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31703 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31704 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31705 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 7 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31706 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31707 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31708 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 1, 0, 3, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31709 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 1, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31710 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31711 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 3, 5, 2, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31712 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 5, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31713 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31714 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31715 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31716 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31717 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31718 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g31719 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 1, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0792
