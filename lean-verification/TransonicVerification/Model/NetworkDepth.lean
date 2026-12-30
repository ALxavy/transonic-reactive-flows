import TransonicVerification.Model.DepthOneNetwork

/-! 有限反应图的深度二：允许长度二的正速率路径，不允许长度三的路径。 -/

namespace TransonicReaction

/-- 不存在长度为三的正速率反应路径。 -/
def IsDepthAtMostTwoNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  ∀ i j k l, net.rate i j * net.rate j k * net.rate k l = 0

/-- 反应网络深度恰为二。 -/
def IsDepthTwoNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  IsDepthAtMostTwoNetwork net ∧ ¬ IsDepthOneNetwork net

/-- 从正入口出发不存在长度为三的正速率反应路径。 -/
def IsInletDepthAtMostTwoNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  ∀ i j k l, net.inlet i * net.rate i j * net.rate j k * net.rate k l = 0

/-- 按入口可达路径计算，网络深度恰为二。 -/
def IsInletDepthTwoNetwork {N : ℕ} (net : LinearNetwork N) : Prop :=
  IsInletDepthAtMostTwoNetwork net ∧ ¬ IsInletDepthOneNetwork net

theorem IsDepthAtMostTwoNetwork.inlet {N : ℕ} {net : LinearNetwork N}
    (hdepth : IsDepthAtMostTwoNetwork net) : IsInletDepthAtMostTwoNetwork net := by
  intro i j k l
  calc
    net.inlet i * net.rate i j * net.rate j k * net.rate k l =
        net.inlet i * (net.rate i j * net.rate j k * net.rate k l) := by ring
    _ = 0 := by rw [hdepth i j k l, mul_zero]

end TransonicReaction
